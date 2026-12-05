//! A written word-only call's flat key, in the same field order as its legacy
//! spelling. Only the existing selected slots supply children.
use super::exact_key::{
    ExactWrittenKey, owned_atom_from_native, owned_atom_from_root, owned_atom_from_slot,
};
use super::*;
use std::cmp::Ordering;

const CALL_RANK: isize = 6;

#[derive(Clone, Debug)]
pub(in crate::kernel::primitives) struct ExactCallKey(Box<[Field]>);

#[derive(Clone, Debug)]
enum Field {
    Call { name: String, length: usize },
    Atom(ExactWrittenKey<'static>),
    End,
}

impl Field {
    fn rank(&self) -> isize {
        match self {
            Self::Call { .. } => CALL_RANK,
            Self::Atom(key) => key.rank(),
            Self::End => -1,
        }
    }

    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Call { name: a, .. }, Self::Call { name: b, .. }) => a.cmp(b),
            (Self::Atom(a), Self::Atom(b)) => a.cmp(b),
            _ => self.rank().cmp(&other.rank()),
        }
    }

    fn hash(&self, state: &mut impl Hasher) {
        match self {
            Self::Call { name, length } => {
                CALL_RANK.hash(state);
                name.hash(state);
                length.hash(state);
            }
            Self::Atom(key) => key.hash(state),
            Self::End => {}
        }
    }
}

enum Children<'a> {
    Slots(std::slice::Iter<'a, WrittenWordSlot>),
    Native(std::slice::Iter<'a, OldMachineTerm>),
}

impl<'a> Children<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Slots(slots) => slots.len(),
            Self::Native(words) => words.len(),
        }
    }

    fn next(&mut self) -> Option<Input<'a>> {
        match self {
            Self::Slots(slots) => slots.next().map(Input::Slot),
            Self::Native(words) => words.next().map(Input::Native),
        }
    }
}

enum Input<'a> {
    Slot(&'a WrittenWordSlot),
    Native(&'a OldMachineTerm),
}

impl ExactCallKey {
    pub(super) fn from_call(call: &WrittenWordCall) -> Option<Self> {
        let (name, slots) = call.parts();
        Self::collect(name, Children::Slots(slots.iter()))
    }

    pub(super) fn from_native(name: &str, words: &[OldMachineTerm]) -> Option<Self> {
        Self::collect(name, Children::Native(words.iter()))
    }

    fn collect<'a>(name: &'a str, children: Children<'a>) -> Option<Self> {
        let header = |name: &str, length| Field::Call {
            name: name.to_owned(),
            length,
        };
        let mut fields = vec![header(name, children.len())];
        let mut pending = vec![children];
        while let Some(frame) = pending.last_mut() {
            let Some(input) = frame.next() else {
                fields.push(Field::End);
                pending.pop();
                continue;
            };
            crate::instrumentation::record_deterministic_work(1);
            match input {
                Input::Slot(WrittenWordSlot::Call(call)) => {
                    let (name, slots) = call.parts();
                    fields.push(header(name, slots.len()));
                    pending.push(Children::Slots(slots.iter()));
                }
                Input::Native(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
                    fields.push(header(name, arguments.len()));
                    pending.push(Children::Native(arguments.iter()));
                }
                Input::Slot(WrittenWordSlot::Produced(producer)) => {
                    let key = if let Some(read) = producer.owned_written_read_key() {
                        read
                    } else {
                        owned_atom_from_root(producer.root()?)?
                    };
                    fields.push(Field::Atom(key));
                }
                Input::Slot(slot) => fields.push(Field::Atom(owned_atom_from_slot(slot)?)),
                Input::Native(word) => fields.push(Field::Atom(owned_atom_from_native(word)?)),
            }
        }
        Some(Self(fields.into_boxed_slice()))
    }

    pub(super) fn rank(&self) -> isize {
        CALL_RANK
    }

    pub(super) fn compare(&self, other: &Self) -> Ordering {
        // Unlike Hash, Vec::cmp considers the length only after its common
        // prefix. End sorts before another argument of the longer call.
        self.0
            .iter()
            .zip(&other.0)
            .map(|(a, b)| a.cmp(b))
            .find(|order| !order.is_eq())
            .unwrap_or_else(|| self.0.len().cmp(&other.0.len()))
    }

    pub(super) fn hash(&self, state: &mut impl Hasher) {
        for field in &self.0 {
            field.hash(state);
        }
    }
}
