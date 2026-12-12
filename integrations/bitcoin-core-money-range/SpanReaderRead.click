import click::bytes;
import click::separation;
verifying "bitcoin-src/src/streams.h";
void SpanReader::read(std::span<std::byte> dst) throws std::ios_base::failure {
    owns this->m_data;
    views std_span_data(this->m_data)[0..std_span_size(this->m_data)];
    owns uninitialized(std_span_data(dst)[0..std_span_size(dst)]);
    ensures old(std_span_size(dst)) <= old(std_span_size(this->m_data));
    ensures std_span_data(this->m_data) == old(std_span_data(this->m_data)) + old(std_span_size(dst));
    ensures std_span_size(this->m_data) == old(std_span_size(this->m_data)) - old(std_span_size(dst));
    ensures forall (k: uint64) { 0u64 <= k and k < old(std_span_size(dst)) implies load<uint8>((old(std_span_data(dst)) + k)) == old(load<uint8>((std_span_data(this->m_data) + k))) and defined(load<uint8>((old(std_span_data(dst)) + k))) };
    exceptional ensures old(std_span_size(this->m_data)) < old(std_span_size(dst));
    exceptional ensures std_span_data(this->m_data) == old(std_span_data(this->m_data));
    exceptional ensures std_span_size(this->m_data) == old(std_span_size(this->m_data));
} by {
    let inputs = region(0).entry;
    // The pinned span descriptor has two adjacent eight-byte fields.
    have separate(memory((this as (uint8 *))[0..8]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by { close(); }
    have separate(memory((this as (uint8 *))[8..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by { close(); }
    have separate(memory((this as (uint8 *))[0..8]) * memory((this as (uint8 *))[8..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by {
        apply(click::separation::separate_star(memory((this as (uint8 *))[0..8]), memory((this as (uint8 *))[8..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])));
    }
    have contains(memory((this as (uint8 *))[0..8]) * memory((this as (uint8 *))[8..16]), memory((this as (uint8 *))[0..16])) by {
        apply(click::separation::contains_joined_ranges(this as (uint8 *), 0, 8, 16));
    }
    have contains(memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by { apply(click::separation::contains_refl(memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))]))); }
    have separate(memory((this as (uint8 *))[0..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by {
        apply(click::separation::separate_restrict(memory((this as (uint8 *))[0..8]) * memory((this as (uint8 *))[8..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))]), memory((this as (uint8 *))[0..16]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])));
    }
    step();
    step();
    branch {
        true => {
            step();
            have old(std_span_size(dst)) == 0u64 by { close(); }
            have forall (k: uint64) { 0u64 <= k and k < old(std_span_size(dst)) implies load<uint8>((old(std_span_data(dst)) + k)) == old(load<uint8>((std_span_data(this->m_data) + k))) and defined(load<uint8>((old(std_span_data(dst)) + k))) } by {
                intro() {
                    intro() {
                        have old(std_span_size(dst)) <= k by {
                            rewrite(old(std_span_size(dst)), 0u64);
                            close();
                        }
                        close();
                    }
                }
            }
        }
        false => {}
    }
    step();
    step();
    branch { true => { step_until(function.exit); } false => {} }
    let { result: output_pointer } = step();
    let output_pointer_returned = call(3).exit;
    let { result: input_pointer } = step();
    let { result: copy_size } = step();
    have copy_size == call(1).result by { close(); }
    have call(2).result == old(std_span_size(this->m_data)) by { close(); }
    have call(1).result <= call(2).result by { close(); }
    have input_pointer == old(std_span_data(this->m_data)) by { close(); }
    step() {
        requires forall (k: uint64) { 0u64 <= k and k < copy_size implies defined(load<uint8>((input_pointer + k))) } by {
            intro() {
                intro() {
                    have k < old(std_span_size(this->m_data)) by { close(); }
                    instantiate(at(function.entry, forall (i: uint64) { 0u64 <= i and i < std_span_size(this->m_data) implies defined(load<uint8>((std_span_data(this->m_data) + i))) }), k);
                    rewrite(input_pointer, old(std_span_data(this->m_data)));
                    close();
                }
            }
        }
        requires separate(memory(((output_pointer as (void *)) as (uint8 *))[0u64..copy_size]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by {
            have separate(memory(at(inputs, std_span_data(dst))[0u64..at(inputs, std_span_size(dst))]), memory(old(std_span_data(this->m_data))[0u64..old(std_span_size(this->m_data))])) by { close(); }
            have output_pointer == at(inputs, std_span_data(dst)) by { close(); }
            have copy_size == at(inputs, std_span_size(dst)) by { close(); }
            rewrite(output_pointer, at(inputs, std_span_data(dst)));
            rewrite(copy_size, at(inputs, std_span_size(dst)));
            close();
        }
    }
    let copied = call(memcpy, 0).exit;
    // Keep the guarded initialization fact at the copy's return point.
    have forall (k: uint64) { 0u64 <= k and k < copy_size implies defined(output_pointer[k]) } by {
        intro() {
            intro() {
                instantiate(forall (j: uint64) { 0u64 <= j and j < copy_size implies defined(output_pointer[j]) }, k);
                close();
            }
        }
    }
    // Keep the memcpy byte equality before the subspan and assignment calls.
    have forall (k: uint64) { 0u64 <= k and k < copy_size implies load<uint8>((output_pointer + (0u64 + k))) == at(call(memcpy, 0).entry, load<uint8>((input_pointer + (0u64 + k)))) } by {
        close();
    }
    have separate(memory((this as (int32 *))[0..2]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { close(); }
    have separate(memory((byte_offset(this, 8) as (uint64 *))[0..1]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { close(); }
    have separate(memory((this as (uint8 *))[0..8]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        close();
    }
    have separate(memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        close();
    }
    have separate(memory((this as (uint8 *))[0..8]) * memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        apply(separation::separate_star(memory((this as (uint8 *))[0..8]), memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])));
    }
    have contains(memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { apply(separation::contains_refl(memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]))); }
    have separate(memory((this as (uint8 *))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        apply(separation::separate_restrict(memory((this as (uint8 *))[0..8]) * memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory((this as (uint8 *))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])));
    }
    have separate(memory(at(copied, (dst as (uint8 *)))[0..8]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { close(); }
    have separate(memory(at(copied, (dst as (uint8 *)))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { close(); }
    have separate(memory(at(copied, (dst as (uint8 *)))[0..8]) * memory(at(copied, (dst as (uint8 *)))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        apply(separation::separate_star(memory(at(copied, (dst as (uint8 *)))[0..8]), memory(at(copied, (dst as (uint8 *)))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])));
    }
    have contains(memory(at(copied, (dst as (uint8 *)))[0..8]) * memory(at(copied, (dst as (uint8 *)))[8..16]), memory(at(copied, (dst as (uint8 *)))[0..16])) by {
        apply(separation::contains_joined_ranges(at(copied, (dst as (uint8 *))), 0, 8, 16));
    }
    have separate(memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by {
        apply(separation::separate_restrict(memory(at(copied, (dst as (uint8 *)))[0..8]) * memory(at(copied, (dst as (uint8 *)))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])));
    }
    step_until(region(18).entry);
    have separate(memory(at(region(17).exit, region(17).result)[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size])) by { close(); }
    step_until(function.exit);
    have old(std_span_size(dst)) == copy_size by { close(); }
    // Transport one destination byte across each later write.
    have forall (k: uint64) { 0u64 <= k and k < old(std_span_size(dst)) implies load<uint8>((old(std_span_data(dst)) + k)) == old(load<uint8>((std_span_data(this->m_data) + k))) and defined(load<uint8>((old(std_span_data(dst)) + k))) } by {
        intro() {
            intro() {
                have k < copy_size by {
                    rewrite(copy_size, old(std_span_size(dst)));
                    close();
                }
                instantiate(at(copied, forall (j: uint64) { 0u64 <= j and j < copy_size implies load<uint8>((output_pointer + (0u64 + j))) == at(call(memcpy, 0).entry, load<uint8>((input_pointer + (0u64 + j)))) }), k);
                have contains(memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::contains_element(at(output_pointer_returned, output_pointer), 0u64, copy_size, k));
                }
                have contains(memory((this as (uint8 *))[0..8]), memory((this as (uint8 *))[0..8])) by { apply(separation::contains_refl(memory((this as (uint8 *))[0..8]))); }
                have separate(memory((this as (uint8 *))[0..8]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::separate_restrict(memory((this as (uint8 *))[0..8]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory((this as (uint8 *))[0..8]), memory(at(output_pointer_returned, output_pointer)[k])));
                }
                have contains(memory((this as (uint8 *))[8..16]), memory((this as (uint8 *))[8..16])) by { apply(separation::contains_refl(memory((this as (uint8 *))[8..16]))); }
                have separate(memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::separate_restrict(memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory((this as (uint8 *))[8..16]), memory(at(output_pointer_returned, output_pointer)[k])));
                }
                have contains(memory((this as (uint8 *))[0..16]), memory((this as (uint8 *))[0..16])) by { apply(separation::contains_refl(memory((this as (uint8 *))[0..16]))); }
                have separate(memory((this as (uint8 *))[0..16]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::separate_restrict(memory((this as (uint8 *))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory((this as (uint8 *))[0..16]), memory(at(output_pointer_returned, output_pointer)[k])));
                }
                have separate(region(18).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by {
                    close();
                }
                have at(region(18).exit, load<uint8>((output_pointer + k))) == at(region(18).entry, load<uint8>((output_pointer + k))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(18));
                }
                have at(call(memcpy, 0).entry, load<uint8>((old(std_span_data(this->m_data)) + k))) == old(load<uint8>((std_span_data(this->m_data) + k))) by {
                    close();
                }
                have contains(memory(at(region(17).exit, region(17).result)[0..16]), memory(at(region(17).exit, region(17).result)[0..16])) by { apply(separation::contains_refl(memory(at(region(17).exit, region(17).result)[0..16]))); }
                have separate(memory(at(region(17).exit, region(17).result)[0..16]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::separate_restrict(memory(at(region(17).exit, region(17).result)[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory(at(region(17).exit, region(17).result)[0..16]), memory(at(output_pointer_returned, output_pointer)[k])));
                }
                have separate(region(15).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by { close(); }
                have at(region(15).exit, load<uint8>((output_pointer + k))) == at(region(15).entry, load<uint8>((output_pointer + k))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(15));
                }
                have separate(region(17).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by { close(); }
                have at(region(17).exit, load<uint8>((output_pointer + k))) == at(region(17).entry, load<uint8>((output_pointer + k))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(17));
                }
                have separate(region(19).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by { close(); }
                have at(region(19).exit, load<uint8>((output_pointer + k))) == at(region(19).entry, load<uint8>((output_pointer + k))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(19));
                }
                have contains(memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(copied, (dst as (uint8 *)))[0..16])) by { apply(separation::contains_refl(memory(at(copied, (dst as (uint8 *)))[0..16]))); }
                have separate(memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(output_pointer_returned, output_pointer)[k])) by {
                    apply(separation::separate_restrict(memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(output_pointer_returned, output_pointer)[0u64..copy_size]), memory(at(copied, (dst as (uint8 *)))[0..16]), memory(at(output_pointer_returned, output_pointer)[k])));
                }
                have separate(region(20).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by {
                    close();
                }
                have at(region(20).exit, load<uint8>((output_pointer + k))) == at(region(20).entry, load<uint8>((output_pointer + k))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(20));
                }
                // Carry initialization through subspan, assignment, and local cleanup.
                instantiate(at(copied, forall (j: uint64) { 0u64 <= j and j < copy_size implies defined(output_pointer[j]) }), k);
                have at(region(15).entry, defined(load<uint8>((output_pointer + k)))) by { close(); }
                have at(region(15).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(15));
                }
                have separate(region(16).footprint, memory(at(output_pointer_returned, output_pointer)[k])) by {
                    close();
                }
                have at(region(16).entry, defined(load<uint8>((output_pointer + k)))) by { close(); }
                have at(region(16).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(16));
                }
                have at(region(17).entry, defined(load<uint8>((output_pointer + k)))) by { close(); }
                have at(region(17).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(17));
                }
                have at(region(18).entry, defined(load<uint8>((output_pointer + k)))) by {
                    close();
                }
                have at(region(18).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(18));
                }
                have at(region(19).entry, defined(load<uint8>((output_pointer + k)))) by {
                    close();
                }
                have at(region(19).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(19));
                }
                have at(region(20).entry, defined(load<uint8>((output_pointer + k)))) by {
                    close();
                }
                have at(region(20).exit, defined(load<uint8>((output_pointer + k)))) by {
                    preserve(memory(at(output_pointer_returned, output_pointer)[k]), region(20));
                }
                have old(std_span_data(dst)) == output_pointer by { close(); }
                all {
                    load<uint8>((old(std_span_data(dst)) + k)) == old(load<uint8>((std_span_data(this->m_data) + k))) => {
                        rewrite(old(std_span_data(dst)), output_pointer);
                        close();
                    }
                    defined(load<uint8>((old(std_span_data(dst)) + k))) => {
                        have separate(region(20).footprint, memory(old(std_span_data(dst))[k])) by { close(); }
                        have at(region(20).entry, defined(load<uint8>((old(std_span_data(dst)) + k)))) by {
                            rewrite(old(std_span_data(dst)), output_pointer);
                            close();
                        }
                        preserve(memory(old(std_span_data(dst))[k]), region(20));
                    }
                }
            }
        }
    }
}
