import click::integer;
import click::separation;
verifying "inputs/lib/rbtree.c";
import "rbtree_erase_callbacks.click";
import "rbtree_change_child.click";
import "rbtree_spine_resources.click";
import "rbtree_refold_to_root.click";
import "rbtree_context_depth.click";

// The rotation helper changes tags and the outer link, retaining both
// already-updated child links of each local node.
resource rb_child_links(p: struct rb_node*, left: struct rb_node*, right: struct rb_node*) {
    owns p->rb_left;
    owns p->rb_right;
    fact p->rb_left == left;
    fact p->rb_right == right;
}

// Preserve the opaque far-subtree link before the parent changes its child.
spec enum RbSavedLink {
    Link(struct rb_node*),
}

resource rb_saved_link(slot: struct rb_node**) {
    field model: RbSavedLink;
    match model {
        RbSavedLink::Link(child) => {
            owns *slot;
            fact *slot == child;
        },
    }
}

resource rb_written_right_link(p: struct rb_node*, child: struct rb_node*) {
    owns p->rb_right;
    fact p->rb_right == child;
}

resource rb_written_left_link(p: struct rb_node*, child: struct rb_node*) {
    owns p->rb_left;
    fact p->rb_left == child;
}

resource rb_red_parent_tag(p: struct rb_node*, up: struct rb_node*) {
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == address(up);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node *)) == up;
}

// Keep the parent's tagged pointer opaque while reading and recoloring its sibling.
resource rb_context_tag(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    owns p->__rb_parent_color;
    fact aligned(up, 8);
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node *)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
}

// Repeated color flips followed by black-sibling cases 3/4 or case 4,
// red-sibling cases 1/2, 1/4, and 1/3/4 in either direction,
// a red-parent exit, or the root exit. Focus and rotation subtrees may be nonempty.

function erase_flips_red_all(ctx: Context) -> int32
decreases ctx
{
    match ctx {
        Context::Top => 1,
        Context::Right(id, above, pc, sibling, up) => match sibling {
            RbTree::Empty => 0,
            RbTree::Node(sid, sp, sc, far, near) => if sc == Color::Black {
                if rb_root_black(far) == 1 {
                    if rb_root_black(near) == 1 {
                        match pc {
                            Color::Red => 1,
                            Color::Black => erase_flips_red_all(up),
                        }
                    } else {
                        1
                    }
                } else {
                    1
                }
            } else {
                match near {
                    RbTree::Empty => 0,
                    RbTree::Node(nid, np, nc, nl, nr) => if nc == Color::Black { 1 } else { 0 },
                }
            },
        },
        Context::Left(id, above, pc, sibling, up) => match sibling {
            RbTree::Empty => 0,
            RbTree::Node(sid, sp, sc, near, far) => if sc == Color::Black {
                if rb_root_black(far) == 1 {
                    if rb_root_black(near) == 1 {
                        match pc {
                            Color::Red => 1,
                            Color::Black => erase_flips_red_all(up),
                        }
                    } else {
                        1
                    }
                } else {
                    1
                }
            } else {
                match near {
                    RbTree::Empty => 0,
                    RbTree::Node(nid, np, nc, nl, nr) => if nc == Color::Black { 1 } else { 0 },
                }
            },
        },
    }
}
function erase_flips_red_all_result(ctx: Context, focus: RbTree) -> RbTree
decreases ctx
{
    match ctx {
        Context::Top => focus,
        Context::Right(id, above, pc, sibling, up) => match sibling {
            RbTree::Empty => match pc {
                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
            },
            RbTree::Node(sid, sp, sc, far, near) => match sc {
                Color::Black => match far {
                    RbTree::Empty => match near {
                        RbTree::Empty => match pc {
                            Color::Red => plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                            Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                        },
                        RbTree::Node(nid, np, nc, nl, nr) => match nc {
                            Color::Black => match pc {
                                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                            },
                            Color::Red => plug(up, RbTree::Node(nid, above, pc, RbTree::Node(sid, nid, Color::Black, far, rb_reparent(nl, sid)), RbTree::Node(id, nid, Color::Black, rb_reparent(nr, id), focus))),
                        },
                    },
                    RbTree::Node(rid, rp, rc, rl, rr) => match rc {
                        Color::Black => match near {
                            RbTree::Empty => match pc {
                                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                            },
                            RbTree::Node(nid, np, nc, nl, nr) => match nc {
                                Color::Black => match pc {
                                    Color::Red => plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                                    Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(sibling, Color::Red), focus)),
                                },
                                Color::Red => plug(up, RbTree::Node(nid, above, pc, RbTree::Node(sid, nid, Color::Black, far, rb_reparent(nl, sid)), RbTree::Node(id, nid, Color::Black, rb_reparent(nr, id), focus))),
                            },
                        },
                        Color::Red => plug(up, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rl, rr), RbTree::Node(id, sid, Color::Black, rb_reparent(near, id), focus))),
                    },
                },
                Color::Red => match near {
                    RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, far, RbTree::Node(id, sid, Color::Black, rb_recolor(rb_reparent(near, id), Color::Red), focus))),
                    RbTree::Node(nid, np, nc, nl, nr) => if rb_color(nl) == Color::Black {
                        if rb_color(nr) == Color::Black {
                            plug(up, RbTree::Node(sid, above, Color::Black, far, RbTree::Node(id, sid, Color::Black, rb_recolor(rb_reparent(near, id), Color::Red), focus)))
                        } else {
                            match nr { RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, far, RbTree::Node(id, sid, Color::Black, rb_recolor(rb_reparent(near, id), Color::Red), focus))), RbTree::Node(iid, ip, ic, il, ir) => plug(Context::Right(sid, above, Color::Black, far, up), RbTree::Node(iid, sid, Color::Red, RbTree::Node(nid, iid, Color::Black, nl, rb_reparent(il, nid)), RbTree::Node(id, iid, Color::Black, rb_reparent(ir, id), focus))), }
                        }
                    } else {
                        match nl { RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, far, RbTree::Node(id, sid, Color::Black, rb_recolor(rb_reparent(near, id), Color::Red), focus))), RbTree::Node(rid, rp, rc, rl, rr) => plug(Context::Right(sid, above, Color::Black, far, up), RbTree::Node(nid, sid, Color::Red, RbTree::Node(rid, nid, Color::Black, rl, rr), RbTree::Node(id, nid, Color::Black, rb_reparent(nr, id), focus))), }
                    },
                },
            },
        },
        Context::Left(id, above, pc, sibling, up) => match sibling {
            RbTree::Empty => match pc {
                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
            },
            RbTree::Node(sid, sp, sc, near, far) => match sc {
                Color::Black => match far {
                    RbTree::Empty => match near {
                        RbTree::Empty => match pc {
                            Color::Red => plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                            Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                        },
                        RbTree::Node(nid, np, nc, nr, nl) => match nc {
                            Color::Black => match pc {
                                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                            },
                            Color::Red => plug(up, RbTree::Node(nid, above, pc, RbTree::Node(id, nid, Color::Black, focus, rb_reparent(nr, id)), RbTree::Node(sid, nid, Color::Black, rb_reparent(nl, sid), far))),
                        },
                    },
                    RbTree::Node(rid, rp, rc, rr, rl) => match rc {
                        Color::Black => match near {
                            RbTree::Empty => match pc {
                                Color::Red => plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                                Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                            },
                            RbTree::Node(nid, np, nc, nr, nl) => match nc {
                                Color::Black => match pc {
                                    Color::Red => plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                                    Color::Black => erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(sibling, Color::Red))),
                                },
                                Color::Red => plug(up, RbTree::Node(nid, above, pc, RbTree::Node(id, nid, Color::Black, focus, rb_reparent(nr, id)), RbTree::Node(sid, nid, Color::Black, rb_reparent(nl, sid), far))),
                            },
                        },
                        Color::Red => plug(up, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, focus, rb_reparent(near, id)), RbTree::Node(rid, sid, Color::Black, rr, rl))),
                    },
                },
                Color::Red => match near {
                    RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, focus, rb_recolor(rb_reparent(near, id), Color::Red)), far)),
                    RbTree::Node(nid, np, nc, nr, nl) => if rb_color(nl) == Color::Black {
                        if rb_color(nr) == Color::Black {
                            plug(up, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, focus, rb_recolor(rb_reparent(near, id), Color::Red)), far))
                        } else {
                            match nr { RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, focus, rb_recolor(rb_reparent(near, id), Color::Red)), far)), RbTree::Node(iid, ip, ic, ir, il) => plug(Context::Left(sid, above, Color::Black, far, up), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, focus, rb_reparent(ir, id)), RbTree::Node(nid, iid, Color::Black, rb_reparent(il, nid), nl))), }
                        }
                    } else {
                        match nl { RbTree::Empty => plug(up, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, focus, rb_recolor(rb_reparent(near, id), Color::Red)), far)), RbTree::Node(rid, rp, rc, rr, rl) => plug(Context::Left(sid, above, Color::Black, far, up), RbTree::Node(nid, sid, Color::Red, RbTree::Node(id, nid, Color::Black, focus, rb_reparent(nr, id)), RbTree::Node(rid, nid, Color::Black, rr, rl))), }
                    },
                },
            },
        },
    }
}

theorem outer_nonblack_node_color(node: struct rb_node*, parent: struct rb_node*, color: Color, left: RbTree, right: RbTree) {
    requires not(rb_root_black(RbTree::Node(node, parent, color, left, right)) == 1);
    ensures color == Color::Red by {
        let ih = induct(color);
        match color {
            Color::Red => { close(); }
            Color::Black => {
                have rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)) == 1 by {
                    reveal(rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)));
                    rewrite(rb_root_black(RbTree::Node(node, parent, Color::Black, left, right)), (1 as int32));
                    close();
                }
                close();
            }
        }
    }
}

theorem outer_black_node_color(node: struct rb_node*, parent: struct rb_node*, color: Color, left: RbTree, right: RbTree) {
    requires rb_root_black(RbTree::Node(node, parent, color, left, right)) == 1;
    ensures color == Color::Black by {
        let ih = induct(color);
        match color {
            Color::Black => { close(); }
            Color::Red => {
                have not(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)) == 1) by {
                    reveal(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)));
                    rewrite(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)), (0 as int32));
                    close();
                }
                close();
            }
        }
    }
}

theorem erase_flips_red_all_right_red_step_empty(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, near), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, RbTree::Empty, near), Color::Red), focus)) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Empty()), Color::Red()), focus))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Node(nid, np, Color::Black(), nl, nr)), Color::Red()), focus))); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_red_step_black(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, rid: struct rb_node*, rp: struct rb_node*, rl: RbTree, rr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), near), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), near), Color::Red), focus)) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Empty), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(rid, rp, Color::Black(), rl, rr), RbTree::Empty()), Color::Red()), focus))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(rid, rp, Color::Black(), rl, rr), RbTree::Node(nid, np, Color::Black(), nl, nr)), Color::Red()), focus))); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_red_step(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, far, near), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, far, near), Color::Red), focus)) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { apply(erase_flips_red_all_right_red_step_empty(id, above, sid, near, up, focus)); close(); }
            RbTree::Node(rid, rp, rc, rl, rr) => {
                apply(outer_black_node_color(rid, rp, rc, rl, rr));
                rewrite(rc, Color::Black);
                apply(erase_flips_red_all_right_red_step_black(id, above, sid, near, rid, rp, rl, rr, up, focus)); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_black_step_empty(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, near), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, RbTree::Empty, near), Color::Red), focus)) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Empty()), Color::Red()), focus))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Node(nid, np, Color::Black(), nl, nr)), Color::Red()), focus))); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_black_step_black(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, rid: struct rb_node*, rp: struct rb_node*, rl: RbTree, rr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), near), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), near), Color::Red), focus)) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Empty), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(rid, rp, Color::Black(), rl, rr), RbTree::Empty()), Color::Red()), focus))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, rp, Color::Black, rl, rr), RbTree::Node(nid, np, Color::Black, nl, nr)), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(rid, rp, Color::Black(), rl, rr), RbTree::Node(nid, np, Color::Black(), nl, nr)), Color::Red()), focus))); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_black_step(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, far, near), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, far, near), Color::Red), focus)) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { apply(erase_flips_red_all_right_black_step_empty(id, above, sid, near, up, focus)); close(); }
            RbTree::Node(rid, rp, rc, rl, rr) => {
                apply(outer_black_node_color(rid, rp, rc, rl, rr));
                rewrite(rc, Color::Black);
                apply(erase_flips_red_all_right_black_step_black(id, above, sid, near, rid, rp, rl, rr, up, focus)); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_red_step_empty(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, near, RbTree::Empty), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, RbTree::Empty), Color::Red))) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Empty()), Color::Red())))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Empty), up), focus));
                rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Empty), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(nid, np, Color::Black(), nl, nr), RbTree::Empty()), Color::Red())))); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_red_step_black(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, rid: struct rb_node*, rp: struct rb_node*, rl: RbTree, rr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, near, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, RbTree::Node(rid, rp, Color::Black, rl, rr)), Color::Red))) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus)); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Node(rid, rp, Color::Black(), rl, rr)), Color::Red())))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus), plug(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(nid, np, Color::Black(), nl, nr), RbTree::Node(rid, rp, Color::Black(), rl, rr)), Color::Red())))); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_red_step(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, near, far), up), focus) == plug(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, far), Color::Red))) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { apply(erase_flips_red_all_left_red_step_empty(id, above, sid, near, up, focus)); close(); }
            RbTree::Node(rid, rp, rc, rl, rr) => {
                apply(outer_black_node_color(rid, rp, rc, rl, rr));
                rewrite(rc, Color::Black);
                apply(erase_flips_red_all_left_red_step_black(id, above, sid, near, rid, rp, rl, rr, up, focus)); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_black_step_empty(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, near, RbTree::Empty), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, RbTree::Empty), Color::Red))) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Empty), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Empty()), Color::Red())))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Empty), up), focus));
                rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Empty), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(nid, np, Color::Black(), nl, nr), RbTree::Empty()), Color::Red())))); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_black_step_black(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, rid: struct rb_node*, rp: struct rb_node*, rl: RbTree, rr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, near, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, RbTree::Node(rid, rp, Color::Black, rl, rr)), Color::Red))) by {
        let ih = induct(near);
        match near {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus)); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Empty(), RbTree::Node(rid, rp, Color::Black(), rl, rr)), Color::Red())))); close(); }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                rewrite(nc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, RbTree::Node(nid, np, Color::Black, nl, nr), RbTree::Node(rid, rp, Color::Black, rl, rr)), up), focus), erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black(), focus, rb_recolor(RbTree::Node(sid, id, Color::Black(), RbTree::Node(nid, np, Color::Black(), nl, nr), RbTree::Node(rid, rp, Color::Black(), rl, rr)), Color::Red())))); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_black_step(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, near: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    requires rb_root_black(near) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, near, far), up), focus) == erase_flips_red_all_result(up, RbTree::Node(id, above, Color::Black, focus, rb_recolor(RbTree::Node(sid, id, Color::Black, near, far), Color::Red))) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { apply(erase_flips_red_all_left_black_step_empty(id, above, sid, near, up, focus)); close(); }
            RbTree::Node(rid, rp, rc, rl, rr) => {
                apply(outer_black_node_color(rid, rp, rc, rl, rr));
                rewrite(rc, Color::Black);
                apply(erase_flips_red_all_left_black_step_black(id, above, sid, near, rid, rp, rl, rr, up, focus)); close();
            }
        }
    }
}

theorem erase_flips_red_all_left_inner_result(id: struct rb_node*, above: struct rb_node*, pc: Color, sid: struct rb_node*, rid: struct rb_node*, rl: RbTree, rr: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rl, rr), far), up), focus) == plug(up, RbTree::Node(rid, above, pc, RbTree::Node(id, rid, Color::Black, focus, rb_reparent(rl, id)), RbTree::Node(sid, rid, Color::Black, rb_reparent(rr, sid), far))) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rl, rr), RbTree::Empty), up), focus)); rewrite(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rl, rr), RbTree::Empty), up), focus), plug(up, RbTree::Node(rid, above, pc, RbTree::Node(id, rid, Color::Black(), focus, rb_reparent(rl, id)), RbTree::Node(sid, rid, Color::Black(), rb_reparent(rr, sid), RbTree::Empty())))); close(); }
            RbTree::Node(fid, fp, fc, fl, fr) => {
                apply(outer_black_node_color(fid, fp, fc, fl, fr));
                rewrite(fc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rl, rr), RbTree::Node(fid, fp, Color::Black, fl, fr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rl, rr), RbTree::Node(fid, fp, Color::Black, fl, fr)), up), focus), plug(up, RbTree::Node(rid, above, pc, RbTree::Node(id, rid, Color::Black(), focus, rb_reparent(rl, id)), RbTree::Node(sid, rid, Color::Black(), rb_reparent(rr, sid), RbTree::Node(fid, fp, Color::Black(), fl, fr))))); close();
            }
        }
    }
}

theorem erase_flips_red_all_right_inner_result(id: struct rb_node*, above: struct rb_node*, pc: Color, sid: struct rb_node*, rid: struct rb_node*, rl: RbTree, rr: RbTree, far: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(far) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, far, RbTree::Node(rid, sid, Color::Red, rl, rr)), up), focus) == plug(up, RbTree::Node(rid, above, pc, RbTree::Node(sid, rid, Color::Black, far, rb_reparent(rl, sid)), RbTree::Node(id, rid, Color::Black, rb_reparent(rr, id), focus))) by {
        let ih = induct(far);
        match far {
            RbTree::Empty => { reveal(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, sid, Color::Red, rl, rr)), up), focus)); rewrite(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Empty, RbTree::Node(rid, sid, Color::Red, rl, rr)), up), focus), plug(up, RbTree::Node(rid, above, pc, RbTree::Node(sid, rid, Color::Black(), RbTree::Empty(), rb_reparent(rl, sid)), RbTree::Node(id, rid, Color::Black(), rb_reparent(rr, id), focus)))); close(); }
            RbTree::Node(fid, fp, fc, fl, fr) => {
                apply(outer_black_node_color(fid, fp, fc, fl, fr));
                rewrite(fc, Color::Black);
                reveal(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(fid, fp, Color::Black, fl, fr), RbTree::Node(rid, sid, Color::Red, rl, rr)), up), focus));
                rewrite(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(fid, fp, Color::Black, fl, fr), RbTree::Node(rid, sid, Color::Red, rl, rr)), up), focus), plug(up, RbTree::Node(rid, above, pc, RbTree::Node(sid, rid, Color::Black(), RbTree::Node(fid, fp, Color::Black(), fl, fr), rb_reparent(rl, sid)), RbTree::Node(id, rid, Color::Black(), rb_reparent(rr, id), focus)))); close();
            }
        }
    }
}

theorem black_root_has_black_color(tree: RbTree) {
    requires rb_root_black(tree) == 1;
    ensures rb_color(tree) == Color::Black by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { reveal(rb_color(RbTree::Empty)); rewrite(rb_color(RbTree::Empty), Color::Black()); close(); }
            RbTree::Node(id, p, c, l, r) => {
                apply(outer_black_node_color(id, p, c, l, r));
                reveal(rb_color(RbTree::Node(id, p, c, l, r)));
                rewrite(rb_color(RbTree::Node(id, p, c, l, r)), c); close();
            }
        }
    }
}
theorem erase_flips_red_all_right_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, nid: struct rb_node*, far: RbTree, nl: RbTree, nr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(nl) == 1;
    requires rb_root_black(nr) == 1;
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, far, RbTree::Node(nid, sid, Color::Black, nl, nr)), up), focus) == plug(up, RbTree::Node(sid, above, Color::Black, far, RbTree::Node(id, sid, Color::Black, RbTree::Node(nid, id, Color::Red, nl, nr), focus))) by {
        apply(black_root_has_black_color(nl));
        apply(black_root_has_black_color(nr));
        reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, far, RbTree::Node(nid, sid, Color::Black, nl, nr)), up), focus));
        rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, far, RbTree::Node(nid, sid, Color::Black, nl, nr)), up), focus), (if rb_color(nl) == Color::Black() { (if rb_color(nr) == Color::Black() { plug(up, RbTree::Node(sid, above, Color::Black(), far, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red()), focus))) } else { match nr { RbTree::Empty() => plug(up, RbTree::Node(sid, above, Color::Black(), far, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red()), focus))), RbTree::Node(iid, ip, ic, il, ir) => plug(Context::Right(sid, above, Color::Black(), far, up), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(nid, iid, Color::Black(), nl, rb_reparent(il, nid)), RbTree::Node(id, iid, Color::Black(), rb_reparent(ir, id), focus))) } }) } else { match nl { RbTree::Empty() => plug(up, RbTree::Node(sid, above, Color::Black(), far, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red()), focus))), RbTree::Node(rid, rp, rc, rl, rr) => plug(Context::Right(sid, above, Color::Black(), far, up), RbTree::Node(nid, sid, Color::Red(), RbTree::Node(rid, nid, Color::Black(), rl, rr), RbTree::Node(id, nid, Color::Black(), rb_reparent(nr, id), focus))) } }));
        reveal(rb_reparent(RbTree::Node(nid, sid, Color::Black, nl, nr), id));
        rewrite(rb_reparent(RbTree::Node(nid, sid, Color::Black, nl, nr), id), RbTree::Node(nid, id, Color::Black(), nl, nr));
        reveal(rb_recolor(RbTree::Node(nid, id, Color::Black, nl, nr), Color::Red));
        rewrite(rb_recolor(RbTree::Node(nid, id, Color::Black, nl, nr), Color::Red), RbTree::Node(nid, id, Color::Red(), nl, nr));
        rewrite(rb_color(nl), Color::Black); rewrite(rb_color(nr), Color::Black); close();
    }
}

theorem erase_flips_red_all_left_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, nid: struct rb_node*, far: RbTree, nl: RbTree, nr: RbTree, up: Context, focus: RbTree) {
    requires rb_root_black(nr) == 1;
    requires rb_root_black(nl) == 1;
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(nid, sid, Color::Black, nl, nr), far), up), focus) == plug(up, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, focus, RbTree::Node(nid, id, Color::Red, nl, nr)), far)) by {
        apply(black_root_has_black_color(nr));
        apply(black_root_has_black_color(nl));
        reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(nid, sid, Color::Black, nl, nr), far), up), focus));
        rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(nid, sid, Color::Black, nl, nr), far), up), focus), (if rb_color(nr) == Color::Black() { (if rb_color(nl) == Color::Black() { plug(up, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red())), far)) } else { match nl { RbTree::Empty() => plug(up, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red())), far)), RbTree::Node(iid, ip, ic, ir, il) => plug(Context::Left(sid, above, Color::Black(), far, up), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(id, iid, Color::Black(), focus, rb_reparent(ir, id)), RbTree::Node(nid, iid, Color::Black(), rb_reparent(il, nid), nr))) } }) } else { match nr { RbTree::Empty() => plug(up, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(nid, sid, Color::Black(), nl, nr), id), Color::Red())), far)), RbTree::Node(rid, rp, rc, rr, rl) => plug(Context::Left(sid, above, Color::Black(), far, up), RbTree::Node(nid, sid, Color::Red(), RbTree::Node(id, nid, Color::Black(), focus, rb_reparent(nl, id)), RbTree::Node(rid, nid, Color::Black(), rr, rl))) } }));
        reveal(rb_reparent(RbTree::Node(nid, sid, Color::Black, nl, nr), id));
        rewrite(rb_reparent(RbTree::Node(nid, sid, Color::Black, nl, nr), id), RbTree::Node(nid, id, Color::Black(), nl, nr));
        reveal(rb_recolor(RbTree::Node(nid, id, Color::Black, nl, nr), Color::Red));
        rewrite(rb_recolor(RbTree::Node(nid, id, Color::Black, nl, nr), Color::Red), RbTree::Node(nid, id, Color::Red(), nl, nr));
        rewrite(rb_color(nr), Color::Black); rewrite(rb_color(nl), Color::Black); close();
    }
}

theorem erase_flips_red_all_right_inner_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, zid: struct rb_node*, iid: struct rb_node*,
    srm: RbTree, zlm: RbTree, ilm: RbTree, irm: RbTree, um: Context, focus: RbTree) {
    requires rb_root_black(zlm) == 1;
    ensures plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), focus))) == erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm))), um), focus) by {
        reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm))), um), focus));
        rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm))), um), focus), (if rb_color(zlm) == Color::Black() { (if rb_color(RbTree::Node(iid, zid, Color::Red(), ilm, irm)) == Color::Black() { plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(iid, zid, Color::Red(), ilm, irm)), id), Color::Red()), focus))) } else { match RbTree::Node(iid, zid, Color::Red(), ilm, irm) { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(iid, zid, Color::Red(), ilm, irm)), id), Color::Red()), focus))), RbTree::Node(iid, ip, ic, il, ir) => plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(zid, iid, Color::Black(), zlm, rb_reparent(il, zid)), RbTree::Node(id, iid, Color::Black(), rb_reparent(ir, id), focus))) } }) } else { match zlm { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(iid, zid, Color::Red(), ilm, irm)), id), Color::Red()), focus))), RbTree::Node(rid, rp, rc, rl, rr) => plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(rid, zid, Color::Black(), rl, rr), RbTree::Node(id, zid, Color::Black(), rb_reparent(RbTree::Node(iid, zid, Color::Red(), ilm, irm), id), focus))) } }));
        apply(black_root_has_black_color(zlm)); rewrite(rb_color(zlm), Color::Black); reveal(rb_color(RbTree::Node(iid, zid, Color::Red, ilm, irm))); rewrite(rb_color(RbTree::Node(iid, zid, Color::Red, ilm, irm)), Color::Red()); close();
    }
}

theorem erase_flips_red_all_left_inner_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, zid: struct rb_node*, iid: struct rb_node*,
    srm: RbTree, zrm: RbTree, ilm: RbTree, irm: RbTree, um: Context, focus: RbTree) {
    requires rb_root_black(zrm) == 1;
    ensures plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, focus, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))) == erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), srm), um), focus) by {
        reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), srm), um), focus));
        rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), srm), um), focus), (if rb_color(zrm) == Color::Black() { (if rb_color(RbTree::Node(iid, zid, Color::Red(), ilm, irm)) == Color::Black() { plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(iid, zid, Color::Red(), ilm, irm), zrm), id), Color::Red())), srm)) } else { match RbTree::Node(iid, zid, Color::Red(), ilm, irm) { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(iid, zid, Color::Red(), ilm, irm), zrm), id), Color::Red())), srm)), RbTree::Node(iid, ip, ic, ir, il) => plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(id, iid, Color::Black(), focus, rb_reparent(ir, id)), RbTree::Node(zid, iid, Color::Black(), rb_reparent(il, zid), zrm))) } }) } else { match zrm { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(iid, zid, Color::Red(), ilm, irm), zrm), id), Color::Red())), srm)), RbTree::Node(rid, rp, rc, rr, rl) => plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(id, zid, Color::Black(), focus, rb_reparent(RbTree::Node(iid, zid, Color::Red(), ilm, irm), id)), RbTree::Node(rid, zid, Color::Black(), rr, rl))) } }));
        apply(black_root_has_black_color(zrm)); rewrite(rb_color(zrm), Color::Black); reveal(rb_color(RbTree::Node(iid, zid, Color::Red, ilm, irm))); rewrite(rb_color(RbTree::Node(iid, zid, Color::Red, ilm, irm)), Color::Red()); close();
    }
}

theorem erase_flips_red_all_right_outer_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, zid: struct rb_node*, rid: struct rb_node*,
    srm: RbTree, zrm: RbTree, rlm: RbTree, rrm: RbTree, um: Context, focus: RbTree) {
    ensures erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm)), um), focus) == plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), focus))) by {
        reveal(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm)), um), focus));
        rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm)), um), focus), (if rb_color(RbTree::Node(rid, zid, Color::Red(), rlm, rrm)) == Color::Black() { (if rb_color(zrm) == Color::Black() { plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(rid, zid, Color::Red(), rlm, rrm), zrm), id), Color::Red()), focus))) } else { match zrm { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(rid, zid, Color::Red(), rlm, rrm), zrm), id), Color::Red()), focus))), RbTree::Node(iid, ip, ic, il, ir) => plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(zid, iid, Color::Black(), RbTree::Node(rid, zid, Color::Red(), rlm, rrm), rb_reparent(il, zid)), RbTree::Node(id, iid, Color::Black(), rb_reparent(ir, id), focus))) } }) } else { match RbTree::Node(rid, zid, Color::Red(), rlm, rrm) { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), RbTree::Node(rid, zid, Color::Red(), rlm, rrm), zrm), id), Color::Red()), focus))), RbTree::Node(rid, rp, rc, rl, rr) => plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(rid, zid, Color::Black(), rl, rr), RbTree::Node(id, zid, Color::Black(), rb_reparent(zrm, id), focus))) } }));
        reveal(rb_color(RbTree::Node(rid, zid, Color::Red, rlm, rrm)));
        rewrite(rb_color(RbTree::Node(rid, zid, Color::Red, rlm, rrm)), Color::Red());
        close();
    }
}

theorem erase_flips_red_all_left_outer_red_result(id: struct rb_node*, above: struct rb_node*, sid: struct rb_node*, zid: struct rb_node*, rid: struct rb_node*,
    srm: RbTree, zlm: RbTree, rlm: RbTree, rrm: RbTree, um: Context, focus: RbTree) {
    ensures erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), srm), um), focus) == plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, focus, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm))) by {
        reveal(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), srm), um), focus));
        rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), srm), um), focus), (if rb_color(RbTree::Node(rid, zid, Color::Red(), rlm, rrm)) == Color::Black() { (if rb_color(zlm) == Color::Black() { plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(rid, zid, Color::Red(), rlm, rrm)), id), Color::Red())), srm)) } else { match zlm { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(rid, zid, Color::Red(), rlm, rrm)), id), Color::Red())), srm)), RbTree::Node(iid, ip, ic, ir, il) => plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(id, iid, Color::Black(), focus, rb_reparent(ir, id)), RbTree::Node(zid, iid, Color::Black(), rb_reparent(il, zid), RbTree::Node(rid, zid, Color::Red(), rlm, rrm)))) } }) } else { match RbTree::Node(rid, zid, Color::Red(), rlm, rrm) { RbTree::Empty() => plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), focus, rb_recolor(rb_reparent(RbTree::Node(zid, sid, Color::Black(), zlm, RbTree::Node(rid, zid, Color::Red(), rlm, rrm)), id), Color::Red())), srm)), RbTree::Node(rid, rp, rc, rr, rl) => plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(id, zid, Color::Black(), focus, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black(), rr, rl))) } }));
        reveal(rb_color(RbTree::Node(rid, zid, Color::Red, rlm, rrm)));
        rewrite(rb_color(RbTree::Node(rid, zid, Color::Red, rlm, rrm)), Color::Red());
        close();
    }
}

theorem ctx_node_is_left_identity(cid: struct rb_node*, grandparent: struct rb_node*,
ccolor: Color, sibling_model: RbTree, up_model: Context,
p: struct rb_node*) {
    requires ctx_node_is(Context::Left(cid, grandparent, ccolor, sibling_model, up_model),
    p) == 1;

    ensures p == cid;
}

theorem ctx_node_is_right_identity(cid: struct rb_node*, grandparent: struct rb_node*,
ccolor: Color, sibling_model: RbTree, up_model: Context,
p: struct rb_node*) {
    requires ctx_node_is(Context::Right(cid, grandparent, ccolor, sibling_model, up_model),
    p) == 1;

    ensures p == cid;
}

theorem ctx_reroot_top_fixed(p: struct rb_node*) {
    ensures Context::Top == ctx_reroot(Context::Top, p) by {
        reveal(ctx_reroot(Context::Top, p));
        rewrite(ctx_reroot(Context::Top, p), Context::Top());
        close();
    }
}

theorem ctx_reroot_left_fixed(cid: struct rb_node*, grandparent: struct rb_node*,
ccolor: Color, sibling_model: RbTree, up_model: Context,
p: struct rb_node*) {
    requires ctx_node_is(Context::Left(cid, grandparent, ccolor, sibling_model, up_model),
    p) == 1;

    ensures Context::Left(cid, grandparent, ccolor, sibling_model, up_model)
    == ctx_reroot(Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p) by {
        if p == cid {
            reveal(ctx_reroot(
            Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p));
            rewrite(ctx_reroot(
            Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p), Context::Left(p, grandparent, ccolor, sibling_model, up_model));
            rewrite(p, cid);
            close();
        } else {
            have ctx_node_is(
            Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p) != 1 by {
                reveal(ctx_node_is(
                Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p));
                rewrite(ctx_node_is(
                Context::Left(cid, grandparent, ccolor, sibling_model, up_model), p), ((if p == cid { 1 } else { 0 }) as int32));
                have (if p == cid { 1 } else { 0 }) == 0 by close();
                rewrite((if p == cid { 1 } else { 0 }), 0);
                close();
            }
            close();
        }
    }
}

theorem ctx_reroot_right_fixed(cid: struct rb_node*, grandparent: struct rb_node*,
ccolor: Color, sibling_model: RbTree, up_model: Context,
p: struct rb_node*) {
    requires ctx_node_is(Context::Right(cid, grandparent, ccolor, sibling_model, up_model),
    p) == 1;

    ensures Context::Right(cid, grandparent, ccolor, sibling_model, up_model)
    == ctx_reroot(Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p) by {
        if p == cid {
            reveal(ctx_reroot(
            Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p));
            rewrite(ctx_reroot(
            Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p), Context::Right(p, grandparent, ccolor, sibling_model, up_model));
            rewrite(p, cid);
            close();
        } else {
            have ctx_node_is(
            Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p) != 1 by {
                reveal(ctx_node_is(
                Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p));
                rewrite(ctx_node_is(
                Context::Right(cid, grandparent, ccolor, sibling_model, up_model), p), ((if p == cid { 1 } else { 0 }) as int32));
                have (if p == cid { 1 } else { 0 }) == 0 by close();
                rewrite((if p == cid { 1 } else { 0 }), 0);
                close();
            }
            close();
        }
    }
}

theorem ctx_reroot_fixed(ctx: Context, p: struct rb_node*) {
    requires ctx_node_is(ctx, p) == 1;

    ensures ctx == ctx_reroot(ctx, p) by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_reroot_top_fixed(p));
                close();
            }
            Context::Left(cid, grandparent, ccolor, sibling_model, up_model) => {
                apply(ctx_reroot_left_fixed(cid, grandparent, ccolor, sibling_model,
                up_model, p));
                close();
            }
            Context::Right(cid, grandparent, ccolor, sibling_model, up_model) => {
                apply(ctx_reroot_right_fixed(cid, grandparent, ccolor, sibling_model,
                up_model, p));
                close();
            }
        }
    }
}

theorem rb_root_black_node_color_bit(node: struct rb_node*, parent: struct rb_node*,
color: Color, left: RbTree, right: RbTree) {
    requires rb_root_black(RbTree::Node(node, parent, color, left, right)) == 1;

    ensures color_bit(color) == 1 by {
        let ih = induct(color);
        match color {
            Color::Red => {
                have rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)) != 1 by {
                    reveal(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)));
                    rewrite(rb_root_black(RbTree::Node(node, parent, Color::Red, left, right)), (0 as int32));
                    close();
                }
                close();
            }
            Color::Black => {
                reveal(color_bit(Color::Black));
                rewrite(color_bit(Color::Black), (1 as int32));
                close();
            }
        }
    }
}

theorem ctx_node_is_top_null(p: struct rb_node*) {
    requires ctx_node_is(Context::Top, p) == 1;

    ensures p == 0;
}

function ctx_parent_word(ctx: Context, word: uint64) -> int32 {
    match ctx {
        Context::Top => if word == 0 { 1 } else { if word == 1 { 1 } else { 0 } },
        Context::Left(id, above, pc, sibling, up) => if word == address(id) { 1 } else { if word == address(id) + 1 { 1 } else { 0 } },
        Context::Right(id, above, pc, sibling, up) => if word == address(id) { 1 } else { if word == address(id) + 1 { 1 } else { 0 } },
    }
}

theorem aligned_parent_word_from_bit(p: void*, bit: int32) {
    requires aligned(p, 8);
    requires 0 <= bit;
    requires bit <= 1;
    ensures (address(p) | bit) == address(p) + bit by {
        if bit == 0 { rewrite(bit, 0); close(); } else {
            have 1 <= bit by { deduce(0 <= bit, not(bit == 0)); }
            have bit == 1 by { deduce(1 <= bit, bit <= 1); }
            rewrite(bit, 1);
            have (address(p) & 7u64) == 0u64 by close();
            apply(click::integer::uint64_mask_subset(address(p), 7u64, 1u64));
            apply(click::integer::uint64_or_disjoint(address(p), 1u64));
        }
    }
}

theorem erase_parent_word_matches_neither(word: uint64, first: uint64, second: uint64) {
    requires word != first;
    requires word != second;
    ensures (if word == first { 1 } else { if word == second { 1 } else { 0 } }) == 0 by {
        have (if word == first { 1 } else { (if word == second { 1 } else { 0 }) }) == (if word == second { 1 } else { 0 }) by {
            close();
        }
        rewrite((if word == first { 1 } else { (if word == second { 1 } else { 0 }) }), (if word == second { 1 } else { 0 }));
        have (if word == second { 1 } else { 0 }) == 0 by {
            close();
        }
        rewrite((if word == second { 1 } else { 0 }), 0);
        close();
    }
}

void __rb_rotate_set_parents(struct rb_node* old, struct rb_node* new,
struct rb_root* root, int32 color) {
    consumes c: ctx_at(old, root);
    owns old->__rb_parent_color;
    owns new->__rb_parent_color;
    requires old != 0;
    requires new != 0;
    requires aligned(new, 8);
    requires 0 <= color;
    requires color <= 1;
    requires ctx_parent_word(c.model, old->__rb_parent_color) == 1;
    requires ((old->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(c.model);
    produces after: ctx_at(new, root);
    ensures after.model == old(c.model);
    ensures new->__rb_parent_color == old(old->__rb_parent_color);
    ensures old->__rb_parent_color == address(new) + color;
    ensures ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model));
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *)) == new;
} by {
    match c.model {
        Context::Top => {
            unfold(c);
            let d = fold(ctx_at(old, root), { model: Context::Top });
            have ctx_parent_word(d.model, old->__rb_parent_color) == 1;
            have (old->__rb_parent_color & ~3) == 0 by {
                if old->__rb_parent_color == 0 {
                    rewrite(old->__rb_parent_color, 0); close();
                } else {
                    have old->__rb_parent_color == 1 by {
                        if old->__rb_parent_color == 1 { close(); } else {
                            have ctx_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, Context::Top);
                                reveal(ctx_parent_word(Context::Top, old->__rb_parent_color));
                                rewrite(ctx_parent_word(Context::Top, old->__rb_parent_color), ((if (old->__rb_parent_color as uint64) == 0 { 1 } else { (if (old->__rb_parent_color as uint64) == 1 { 1 } else { 0 }) }) as int32));
                                apply(erase_parent_word_matches_neither(old->__rb_parent_color, 0u64, 1u64));
                            }
                            have not(ctx_parent_word(d.model, old->__rb_parent_color) == 1) by {
                                rewrite(ctx_parent_word(d.model, old->__rb_parent_color), 0);
                                close();
                            }
                            close();
                        }
                    }
                    rewrite(old->__rb_parent_color, 1); close();
                }
            }
            step(); step();
            have ctx_node_is(d.model, parent) == 1;
            step(); step();
            apply(aligned_parent_word_from_bit(new, color));
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color)); close();
            }
            have ctx_node_is(d.model, parent) == 1;
            let { links: incoming, frame: outer_frame } = detach_erase_links(old, parent, root, { before: d });
            let { updated: linked } = step(__rb_change_child, { links: incoming });
            have linked.model == outer_frame.model;
            have linked.sibling_ptr == outer_frame.sibling_ptr;
            have linked.tag == outer_frame.tag;
            have linked.above == outer_frame.above;
            let { updated: after } = attach_erase_links(new, parent, root, { links: linked, frame: outer_frame });
            step_until(function.exit);
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model)) by {
                rewrite(new->__rb_parent_color, old(old->__rb_parent_color));
                close();
            }
        },
        Context::Left(id, above, pc, sibling, up) => {
            reveal(ctx_identity(Context::Left(id, above, pc, sibling, up)));
            let { sibling: s, up: u } = unfold(c);
            let d = fold(ctx_at(old, root), { model: Context::Left(id, above, pc, sibling, up), sibling: s, up: u });
            have ctx_parent_word(d.model, old->__rb_parent_color) == 1;
            have (old->__rb_parent_color & ~3) == address(id) by {
                if old->__rb_parent_color == address(id) {
                    deduce(old->__rb_parent_color == address(id), aligned(id, 8));
                } else {
                    have old->__rb_parent_color == address(id) + 1 by {
                        if old->__rb_parent_color == address(id) + 1 { close(); } else {
                            have ctx_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, Context::Left(id, above, pc, sibling, up)); reveal(ctx_parent_word(Context::Left(id, above, pc, sibling, up), old->__rb_parent_color)); rewrite(ctx_parent_word(Context::Left(id, above, pc, sibling, up), old->__rb_parent_color), ((if (old->__rb_parent_color as uint64) == address(id) { 1 } else { (if (old->__rb_parent_color as uint64) == (address(id) + 1) { 1 } else { 0 }) }) as int32));
                                apply(erase_parent_word_matches_neither(old->__rb_parent_color, address(id), address(id) + 1u64));
                            }
                            have not(ctx_parent_word(d.model, old->__rb_parent_color) == 1) by {
                                rewrite(ctx_parent_word(d.model, old->__rb_parent_color), 0);
                                close();
                            }
                            close();
                        }
                    }
                    deduce(old->__rb_parent_color == address(id) + 1, aligned(id, 8));
                }
            }
            step(); step();
            have parent == id;
            have ctx_node_is(d.model, parent) == 1 by {
                rewrite(d.model, Context::Left(id, above, pc, sibling, up));
                rewrite(parent, id);
                reveal(ctx_node_is(Context::Left(id, above, pc, sibling, up), id));
                rewrite(ctx_node_is(Context::Left(id, above, pc, sibling, up), id), ((if id == id { 1 } else { 0 }) as int32));
                close();
            }
            step(); step();
            apply(aligned_parent_word_from_bit(new, color));
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color)); close();
            }
            have ctx_node_is(d.model, parent) == 1;
            let { links: incoming, frame: outer_frame } = detach_erase_links(old, parent, root, { before: d });
            let { updated: linked } = step(__rb_change_child, { links: incoming });
            have linked.model == outer_frame.model;
            have linked.sibling_ptr == outer_frame.sibling_ptr;
            have linked.tag == outer_frame.tag;
            have linked.above == outer_frame.above;
            let { updated: after } = attach_erase_links(new, parent, root, { links: linked, frame: outer_frame });
            step_until(function.exit);
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model)) by {
                rewrite(new->__rb_parent_color, old(old->__rb_parent_color));
                close();
            }
        },
        Context::Right(id, above, pc, sibling, up) => {
            reveal(ctx_identity(Context::Right(id, above, pc, sibling, up)));
            let { sibling: s, up: u } = unfold(c);
            let d = fold(ctx_at(old, root), { model: Context::Right(id, above, pc, sibling, up), sibling: s, up: u });
            have ctx_parent_word(d.model, old->__rb_parent_color) == 1;
            have (old->__rb_parent_color & ~3) == address(id) by {
                if old->__rb_parent_color == address(id) {
                    deduce(old->__rb_parent_color == address(id), aligned(id, 8));
                } else {
                    have old->__rb_parent_color == address(id) + 1 by {
                        if old->__rb_parent_color == address(id) + 1 { close(); } else {
                            have ctx_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, Context::Right(id, above, pc, sibling, up)); reveal(ctx_parent_word(Context::Right(id, above, pc, sibling, up), old->__rb_parent_color)); rewrite(ctx_parent_word(Context::Right(id, above, pc, sibling, up), old->__rb_parent_color), ((if (old->__rb_parent_color as uint64) == address(id) { 1 } else { (if (old->__rb_parent_color as uint64) == (address(id) + 1) { 1 } else { 0 }) }) as int32));
                                apply(erase_parent_word_matches_neither(old->__rb_parent_color, address(id), address(id) + 1u64));
                            }
                            have not(ctx_parent_word(d.model, old->__rb_parent_color) == 1) by {
                                rewrite(ctx_parent_word(d.model, old->__rb_parent_color), 0);
                                close();
                            }
                            close();
                        }
                    }
                    deduce(old->__rb_parent_color == address(id) + 1, aligned(id, 8));
                }
            }
            step(); step();
            have parent == id;
            have ctx_node_is(d.model, parent) == 1 by {
                rewrite(d.model, Context::Right(id, above, pc, sibling, up));
                rewrite(parent, id);
                reveal(ctx_node_is(Context::Right(id, above, pc, sibling, up), id));
                rewrite(ctx_node_is(Context::Right(id, above, pc, sibling, up), id), ((if id == id { 1 } else { 0 }) as int32));
                close();
            }
            step(); step();
            apply(aligned_parent_word_from_bit(new, color));
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color)); close();
            }
            have ctx_node_is(d.model, parent) == 1;
            let { links: incoming, frame: outer_frame } = detach_erase_links(old, parent, root, { before: d });
            let { updated: linked } = step(__rb_change_child, { links: incoming });
            have linked.model == outer_frame.model;
            have linked.sibling_ptr == outer_frame.sibling_ptr;
            have linked.tag == outer_frame.tag;
            have linked.above == outer_frame.above;
            let { updated: after } = attach_erase_links(new, parent, root, { links: linked, frame: outer_frame });
            step_until(function.exit);
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model)) by {
                rewrite(new->__rb_parent_color, old(old->__rb_parent_color));
                close();
            }
        },
    }
}

theorem color_bit_nonzero_is_one(color: Color) {
    requires not(color_bit(color) == 0);
    ensures color_bit(color) == 1 by {
        let ih = induct(color);
        match color {
            Color::Red => {
                have color_bit(Color::Red) == 0 by {
                    reveal(color_bit(Color::Red));
                    rewrite(color_bit(Color::Red), (0 as int32));
                    close();
                }
                close();
            }
            Color::Black => { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
        }
    }
}

theorem aligned_parent_color_word(p: void*, color: Color) {
    requires aligned(p, 8);
    ensures (color_bit(color) | address(p)) == address(p) + color_bit(color) by {
        match color {
            Color::Red => { rewrite(color, Color::Red); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); },
            Color::Black => {
                rewrite(color, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32));
                deduce(aligned(p, 8));
            },
        }
    }
}

theorem aligned_parent_color_bit(p: void*, color: Color) {
    requires aligned(p, 8);
    ensures ((address(p) + color_bit(color)) & 1) == color_bit(color) by {
        match color {
            Color::Red => {
                rewrite(color, Color::Red); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32));
                have aligned(p, 2) by {
                    deduce(aligned(p, 8));
                }
                close();
            },
            Color::Black => {
                rewrite(color, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32));
                apply(aligned_parent_word_from_bit(p, 1));
                rewrite((address(p) + 1), (address(p) | 1)); close();
            },
        }
    }
}

theorem aligned_or_black_tag(p: void*) {
    requires aligned(p, 8);
    ensures (address(p) | 1) == address(p) + 1 by deduce(aligned(p, 8));
}

theorem ctx_parent_word_from_color(ctx: Context, parent: struct rb_node*, word: uint64, color: Color) {
    requires ctx_node_is(ctx, parent) == 1;
    requires word == address(parent) + color_bit(color);
    ensures ctx_parent_word(ctx, word) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                have parent == 0 by { apply(ctx_node_is_top_null(parent)); close(); }
                if color_bit(color) == 0 {
                    have word == 0 by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, 0); rewrite(color_bit(color), 0); close(); }
                    have ctx_parent_word(Context::Top, 0) == 1;
                    rewrite(word, 0); close();
                } else {
                    apply(color_bit_nonzero_is_one(color));
                    have word == 1 by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, 0); rewrite(color_bit(color), 1); close(); }
                    rewrite(word, 1); reveal(ctx_parent_word(Context::Top, 1)); rewrite(ctx_parent_word(Context::Top, 1), ((if (1 as uint64) == 0 { 1 } else { (if (1 as uint64) == 1 { 1 } else { 0 }) }) as int32)); close();
                }
            }
            Context::Left(id, above, pc, sibling, up) => {
                have parent == id by { apply(ctx_node_is_left_identity(id, above, pc, sibling, up, parent)); close(); }
                if color_bit(color) == 0 {
                    have word == address(id) by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, id); rewrite(color_bit(color), 0); close(); }
                    rewrite(word, address(id)); reveal(ctx_parent_word(Context::Left(id, above, pc, sibling, up), address(id))); close();
                } else {
                    apply(color_bit_nonzero_is_one(color));
                    have word == address(id) + 1 by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, id); rewrite(color_bit(color), 1); close(); }
                    rewrite(word, address(id) + 1); reveal(ctx_parent_word(Context::Left(id, above, pc, sibling, up), address(id) + 1)); close();
                }
            }
            Context::Right(id, above, pc, sibling, up) => {
                have parent == id by { apply(ctx_node_is_right_identity(id, above, pc, sibling, up, parent)); close(); }
                if color_bit(color) == 0 {
                    have word == address(id) by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, id); rewrite(color_bit(color), 0); close(); }
                    rewrite(word, address(id)); reveal(ctx_parent_word(Context::Right(id, above, pc, sibling, up), address(id))); close();
                } else {
                    apply(color_bit_nonzero_is_one(color));
                    have word == address(id) + 1 by { rewrite(word, address(parent) + color_bit(color)); rewrite(parent, id); rewrite(color_bit(color), 1); close(); }
                    rewrite(word, address(id) + 1); reveal(ctx_parent_word(Context::Right(id, above, pc, sibling, up), address(id) + 1)); close();
                }
            }
        }
    }
}

void rb_set_parent_color(struct rb_node* rb, struct rb_node* p, int32 color) {
    owns rb->__rb_parent_color;
    requires 0 <= color;
    requires color <= 1;
    requires aligned(p, 8);
    ensures rb->__rb_parent_color == (address(p) | color);
    ensures ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
} by {
    have aligned(p, 2) by {
        deduce(aligned(p, 8));
    }
    have aligned(p, 4) by {
        deduce(aligned(p, 8));
    }
    step();
    have rb->__rb_parent_color == address(p) + color by close();
    apply(aligned_parent_word_from_bit(p, color));
    have rb->__rb_parent_color == (address(p) | color) by {
        rewrite((address(p) | color), address(p) + color);
        close();
    }
    have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
    step();
}

theorem erase_color_not_black(c: Color) {
    requires not(c == Color::Black);
    ensures c == Color::Red by {
        let ih = induct(c);
        match c {
            Color::Red => {
                close();
            }
            Color::Black => {
                have Color::Black == Color::Black by close();
                close();
            }
        }
    }
}

theorem erase_red_near_left(id: struct rb_node*, above: struct rb_node*, pc: Color, sid: struct rb_node*, sp: struct rb_node*, near: RbTree, far: RbTree, up: Context, height: Nat) {
    requires rb_root_black(near) == 1;
    requires black_height(near) == Nat::Succ(height);
    ensures erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, Color::Red, near, far), up)) == 1 by {
        let ih = induct(near);
        match near {
            RbTree::Empty => {
                have Nat::Zero == Nat::Succ(height);
                close();
            }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                reveal(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, Color::Red, RbTree::Node(nid, np, nc, nl, nr), far), up)));
                rewrite(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, Color::Red, RbTree::Node(nid, np, nc, nl, nr), far), up)), ((if Color::Red() == Color::Black() { (if rb_root_black(far) == 1 { (if rb_root_black(RbTree::Node(nid, np, nc, nl, nr)) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match RbTree::Node(nid, np, nc, nl, nr) { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                close();
            }
        }
    }
}

theorem erase_frame_left(id: struct rb_node*, above: struct rb_node*, pc: Color, sibling: RbTree, up: Context, height: Nat) {
    requires is_rb(sibling) == 1;
    requires black_height(sibling) == Nat::Succ(height);
    requires erase_flips_red_all(up) == 1;
    ensures erase_flips_red_all(Context::Left(id, above, pc, sibling, up)) == 1 by {
        let ih = induct(sibling);
        match sibling {
            RbTree::Empty => {
                have Nat::Zero == Nat::Succ(height) by {
                    reveal(black_height(RbTree::Empty));
                    rewrite(Nat::Zero, black_height(RbTree::Empty));
                    close();
                }
                close();
            }
            RbTree::Node(sid, sp, sc, l, r) => {
                if sc == Color::Black {
                    if pc == Color::Black {
                        reveal(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)));
                        rewrite(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)), ((if sc == Color::Black() { (if rb_root_black(r) == 1 { (if rb_root_black(l) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match l { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                        if rb_root_black(l) == 1 {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                        }
                        else {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                        }
                    }
                    else {
                        apply(erase_color_not_black(pc));
                        reveal(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)));
                        rewrite(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)), ((if sc == Color::Black() { (if rb_root_black(r) == 1 { (if rb_root_black(l) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match l { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                        if rb_root_black(l) == 1 {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                        }
                        else {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                        }
                    }
                }
                else {
                    apply(erase_color_not_black(sc));
                    have is_rb(RbTree::Node(sid, sp, Color::Red, l, r)) == 1 by {
                        rewrite(Color::Red, sc);
                        close();
                    }
                    apply(is_rb_red_node_children_are_black(sid, sp, l, r));
                    apply(is_rb_red_node_right_child_is_black(sid, sp, l, r));
                    apply(is_rb_node_black_heights(sid, sp, Color::Red, l, r));
                    apply(black_height_red_node(sid, sp, l, r));
                    have black_height(l) == Nat::Succ(height) by {
                        rewrite(black_height(l), black_height(RbTree::Node(sid, sp, Color::Red, l, r)));
                        rewrite(Color::Red, sc);
                        close();
                    }
                    apply(erase_red_near_left(id, above, pc, sid, sp, l, r, up, height));
                    rewrite(sc, Color::Red);
                    close();
                }
            }
        }
    }
}

theorem erase_red_near_right(id: struct rb_node*, above: struct rb_node*, pc: Color, sid: struct rb_node*, sp: struct rb_node*, near: RbTree, far: RbTree, up: Context, height: Nat) {
    requires rb_root_black(near) == 1;
    requires black_height(near) == Nat::Succ(height);
    ensures erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, Color::Red, far, near), up)) == 1 by {
        let ih = induct(near);
        match near {
            RbTree::Empty => {
                have Nat::Zero == Nat::Succ(height);
                close();
            }
            RbTree::Node(nid, np, nc, nl, nr) => {
                apply(outer_black_node_color(nid, np, nc, nl, nr));
                reveal(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, Color::Red, far, RbTree::Node(nid, np, nc, nl, nr)), up)));
                rewrite(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, Color::Red, far, RbTree::Node(nid, np, nc, nl, nr)), up)), ((if Color::Red() == Color::Black() { (if rb_root_black(far) == 1 { (if rb_root_black(RbTree::Node(nid, np, nc, nl, nr)) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match RbTree::Node(nid, np, nc, nl, nr) { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                close();
            }
        }
    }
}

theorem erase_frame_right(id: struct rb_node*, above: struct rb_node*, pc: Color, sibling: RbTree, up: Context, height: Nat) {
    requires is_rb(sibling) == 1;
    requires black_height(sibling) == Nat::Succ(height);
    requires erase_flips_red_all(up) == 1;
    ensures erase_flips_red_all(Context::Right(id, above, pc, sibling, up)) == 1 by {
        let ih = induct(sibling);
        match sibling {
            RbTree::Empty => {
                have Nat::Zero == Nat::Succ(height);
                close();
            }
            RbTree::Node(sid, sp, sc, l, r) => {
                if sc == Color::Black {
                    if pc == Color::Black {
                        reveal(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)));
                        rewrite(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)), ((if sc == Color::Black() { (if rb_root_black(l) == 1 { (if rb_root_black(r) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match r { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                        if rb_root_black(l) == 1 {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                        }
                        else {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Black);
                                rewrite(erase_flips_red_all(up), 1);
                                close();
                            }
                        }
                    }
                    else {
                        apply(erase_color_not_black(pc));
                        reveal(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)));
                        rewrite(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Node(sid, sp, sc, l, r), up)), ((if sc == Color::Black() { (if rb_root_black(l) == 1 { (if rb_root_black(r) == 1 { match pc { Color::Red() => 1, Color::Black() => erase_flips_red_all(up) } } else { 1 }) } else { 1 }) } else { match r { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                        if rb_root_black(l) == 1 {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                        }
                        else {
                            if rb_root_black(r) == 1 {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                            else {
                                rewrite(sc, Color::Black);
                                rewrite(pc, Color::Red);
                                close();
                            }
                        }
                    }
                }
                else {
                    apply(erase_color_not_black(sc));
                    have is_rb(RbTree::Node(sid, sp, Color::Red, l, r)) == 1 by {
                        rewrite(Color::Red, sc);
                        close();
                    }
                    apply(is_rb_red_node_children_are_black(sid, sp, l, r));
                    apply(is_rb_red_node_right_child_is_black(sid, sp, l, r));
                    apply(is_rb_node_black_heights(sid, sp, Color::Red, l, r));
                    apply(black_height_red_node(sid, sp, l, r));
                    have black_height(r) == Nat::Succ(height) by {
                        rewrite(black_height(r), black_height(l));
                        rewrite(black_height(l), black_height(RbTree::Node(sid, sp, Color::Red, l, r)));
                        rewrite(Color::Red, sc);
                        close();
                    }
                    apply(erase_red_near_right(id, above, pc, sid, sp, r, l, up, height));
                    rewrite(sc, Color::Red);
                    close();
                }
            }
        }
    }
}

theorem erase_flips_red_all_covers_deficit(ctx: Context, height: Nat, focus_color: Color) {
    requires ctx_rb(ctx, Nat::Succ(height), focus_color) == 1;
    ensures erase_flips_red_all(ctx) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(erase_flips_red_all(Context::Top));
                rewrite(erase_flips_red_all(Context::Top), (1 as int32));
                close();
            }
            Context::Left(id, above, pc, sibling, up) => {
                apply(ctx_rb_left_sibling(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                apply(ctx_rb_left_height(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                have black_height(sibling) == Nat::Succ(height) by {
                    rewrite(Nat::Succ(height), black_height(sibling));
                    close();
                }
                apply(ctx_rb_left_up(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                if pc == Color::Black {
                    apply(frame_black_height_black(Nat::Succ(height)));
                    have ctx_rb(up, Nat::Succ(Nat::Succ(height)), Color::Black) == 1 by {
                        rewrite(Nat::Succ(Nat::Succ(height)), frame_black_height(Color::Black, Nat::Succ(height)));
                        rewrite(Color::Black, pc);
                        close();
                    }
                    apply(ih(up, Nat::Succ(height), Color::Black));
                    apply(erase_frame_left(id, above, pc, sibling, up, height));
                    close();
                }
                else {
                    apply(erase_color_not_black(pc));
                    apply(frame_black_height_red(Nat::Succ(height)));
                    have ctx_rb(up, Nat::Succ(height), Color::Red) == 1 by {
                        rewrite(Nat::Succ(height), frame_black_height(Color::Red, Nat::Succ(height)));
                        rewrite(Color::Red, pc);
                        close();
                    }
                    apply(ih(up, height, Color::Red));
                    apply(erase_frame_left(id, above, pc, sibling, up, height));
                    close();
                }
            }
            Context::Right(id, above, pc, sibling, up) => {
                apply(ctx_rb_right_sibling(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                apply(ctx_rb_right_height(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                apply(ctx_rb_right_up(id, above, pc, sibling, up, Nat::Succ(height), focus_color));
                if pc == Color::Black {
                    apply(frame_black_height_black(Nat::Succ(height)));
                    have ctx_rb(up, Nat::Succ(Nat::Succ(height)), Color::Black) == 1 by {
                        rewrite(Nat::Succ(Nat::Succ(height)), frame_black_height(Color::Black, Nat::Succ(height)));
                        rewrite(Color::Black, pc);
                        close();
                    }
                    apply(ih(up, Nat::Succ(height), Color::Black));
                    apply(erase_frame_right(id, above, pc, sibling, up, height));
                    close();
                }
                else {
                    apply(erase_color_not_black(pc));
                    apply(frame_black_height_red(Nat::Succ(height)));
                    have ctx_rb(up, Nat::Succ(height), Color::Red) == 1 by {
                        rewrite(Nat::Succ(height), frame_black_height(Color::Red, Nat::Succ(height)));
                        rewrite(Color::Red, pc);
                        close();
                    }
                    apply(ih(up, height, Color::Red));
                    apply(erase_frame_right(id, above, pc, sibling, up, height));
                    close();
                }
            }
        }
    }
}

theorem sets_low_parent_bit(base: uint64) {
    requires (base & 1u64) == 0u64;
    ensures ((base | 1u64) & 1u64) == 1u64 by {
        have ((base | 1u64) & 1u64) as uint64 == 1u64 by {
            apply(click::integer::uint64_and_or(base, 1u64, 1u64));
        }
        rewrite(((base | 1u64) & 1u64) as uint64, ((base & 1u64) | (1u64 & 1u64)) as uint64);
        close();
    }
}

void ____rb_erase_color(struct rb_node* parent, struct rb_root* root,
void (*augment_rotate)(struct rb_node* old, struct rb_node* new)) {
    consumes c: ctx_at(0, root);
    requires AugmentRotate(augment_rotate);
    requires c.model != Context::Top;
    requires ctx_node_is(c.model, parent) == 1;
    requires ctx_rb(c.model, Nat::Succ(black_height(RbTree::Empty)), Color::Black) == 1;
    requires rb_tree_parent_consistent(plug(c.model, RbTree::Empty)) == 1;
    produces whole: rb_root_at(root);
    ensures whole.model == erase_flips_red_all_result(old(c.model), RbTree::Empty);
    ensures is_rb_root(whole.model) == 1;
    ensures rb_tree_parent_consistent(whole.model) == 1;
    ensures rb_inorder(whole.model) == rb_inorder(plug(old(c.model), RbTree::Empty));
} by {
    reveal(black_height(RbTree::Empty));
    have ctx_rb(c.model, Nat::Succ(Nat::Zero), Color::Black) == 1 by {
        rewrite(Nat::Zero, black_height(RbTree::Empty)); close();
    }
    apply(erase_flips_red_all_covers_deficit(c.model, Nat::Zero, Color::Black));
    have c.model == ctx_reroot(c.model, parent) by {
        apply(ctx_reroot_fixed(c.model, parent));
        close();
    }
    step_until(loop(0).entry);
    have node == 0;
    let t = fold(rb_at(node), { model: RbTree::Empty });
    have is_rb(t.model) == 1 by { rewrite(t.model, RbTree::Empty); reveal(is_rb(RbTree::Empty)); rewrite(is_rb(RbTree::Empty), (1 as int32)); close(); }
    have rb_root_black(t.model) == 1 by { rewrite(t.model, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
    have rb_parent_is(t.model, parent) == 1 by { rewrite(t.model, RbTree::Empty); reveal(rb_parent_is(RbTree::Empty, parent)); rewrite(rb_parent_is(RbTree::Empty, parent), (1 as int32)); close(); }
    loop {
        owns c: ctx_at(node, root);
        owns t: rb_at(node);
        decreases c;
        invariant c.model != Context::Top;
        invariant ctx_node_is(c.model, parent) == 1;
        invariant c.model == ctx_reroot(c.model, parent);
        invariant erase_flips_red_all(c.model) == 1;
        invariant is_rb(t.model) == 1;
        invariant rb_root_black(t.model) == 1;
        invariant rb_parent_is(t.model, parent) == 1;
        invariant ctx_rb(c.model, Nat::Succ(black_height(t.model)), Color::Black) == 1;
        invariant rb_tree_parent_consistent(plug(c.model, t.model)) == 1;
        invariant erase_flips_red_all_result(c.model, t.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty);
        invariant rb_inorder(plug(c.model, t.model)) == rb_inorder(plug(old(c.model), RbTree::Empty));
        initialize by close();
        maintain by {
            let iteration = statement(1).statement(0).entry;
            match c.model {
                Context::Top => { close(); },
                Context::Right(id, above, pc, sm, um) => {
                    have ctx_node_is(Context::Right(id, above, pc, sm, um), parent) == 1 by {
                        rewrite(Context::Right(id, above, pc, sm, um), c.model); close();
                    }
                    have parent == id by {
                        apply(ctx_node_is_right_identity(id, above, pc, sm, um, parent));
                        close();
                    }
                    match sm {
                        RbTree::Empty => {
                            have erase_flips_red_all(c.model) == 0 by {
                                rewrite(c.model, Context::Right(id, above, pc, sm, um)); rewrite(sm, RbTree::Empty);
                                reveal(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Empty, um)));
                                rewrite(erase_flips_red_all(Context::Right(id, above, pc, RbTree::Empty, um)), (0 as int32)); close();
                            }
                            have not(erase_flips_red_all(c.model) == 1) by { rewrite(erase_flips_red_all(c.model), 0); close(); }
                            close();
                        },
                        RbTree::Node(sid, sp, sc, srm, slm) => {
                            match sc {
                                Color::Black => {


                                    have at(iteration, c.model) == c.model by close();
                                    have at(iteration, c.model) == Context::Right(id, above, pc, sm, um) by { rewrite(at(iteration, c.model), c.model); close(); }
                                    let { sibling: s, up: u } = unfold(c);
                                    let saved_parent_tag = fold(rb_context_tag(id, above), { color: pc });
                                    have aligned(id, 8) by { rewrite(id, parent); close(); }
                                    have rb_parent_is(RbTree::Node(sid, sp, sc, srm, slm), id) == 1 by {
                                        rewrite(RbTree::Node(sid, sp, sc, srm, slm), sm); rewrite(id, parent); close();
                                    }
                                    apply(rb_parent_is_node_parent(sid, sp, sc, srm, slm, id));
                                    have s.model == RbTree::Node(sid, id, Color::Black, srm, slm) by {
                                        rewrite(s.model, sm); rewrite(sm, RbTree::Node(sid, sp, sc, srm, slm));
                                        rewrite(sp, id); rewrite(sc, Color::Black); close();
                                    }
                                    have sm == RbTree::Node(sid, id, Color::Black, srm, slm) by {
                                        rewrite(sm, RbTree::Node(sid, sp, sc, srm, slm)); rewrite(sp, id); rewrite(sc, Color::Black); close();
                                    }
                                    have at(iteration, c.model) == Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um) by {
                                        rewrite(at(iteration, c.model), Context::Right(id, above, pc, sm, um)); rewrite(sm, RbTree::Node(sid, id, Color::Black, srm, slm)); close();
                                    }
                                    let { right: sl, left: sr } = unfold(s);
                                    step(); // Read the right child, which is the focus.
                                    let focus_split = region(6).exit;
                                    match t.model ensuring {
                                        owns nt: rb_at(node);
                                        fact nt.model == at(focus_split, t.model);
                                    } {
                                        RbTree::Empty => {
                                            have at(focus_split, t.model) == t.model by close();
                                            have at(focus_split, t.model) == RbTree::Empty by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            unfold(t);
                                            step(); // The right child equals the null focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Empty });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Empty); rewrite(at(focus_split, t.model), RbTree::Empty); close(); }
                                        },
                                        RbTree::Node(tid, tp, tc, trm, tlm) => {
                                            have at(focus_split, t.model) == t.model by close();
                                            have at(focus_split, t.model) == RbTree::Node(tid, tp, tc, trm, tlm) by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            let { right: tl, left: tr } = unfold(t);
                                            step(); // The right child equals the current focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Node(tid, tp, tc, trm, tlm), right: tl, left: tr });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Node(tid, tp, tc, trm, tlm)); rewrite(at(focus_split, t.model), RbTree::Node(tid, tp, tc, trm, tlm)); close(); }
                                        },
                                    }
                                    step(); // Read the left sibling on the mirrored C arm.
                                    have is_rb(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_root_black(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_parent_is(nt.model, parent) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have (sid->__rb_parent_color & 1) == 1 by {
                                        rewrite((sid->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                    }
                                    // Connect the C sibling to its modeled black node.
                                    have at(iteration, id->rb_left) == sid by close();
                                    have parent->rb_left == at(iteration, id->rb_left) by {
                                        rewrite(parent, id); close();
                                    }
                                    have sibling == parent->rb_left by close();
                                    have sibling == sid by close();
                                    have sibling->__rb_parent_color == sid->__rb_parent_color by {
                                        close();
                                    }
                                    have (sibling->__rb_parent_color & 1) == 1 by {
                                        close();
                                    }
                                    have (sibling->__rb_parent_color & 1) != 0 by close();
                                    step(); step(); // Skip the red-sibling rotation.
                                    step(); // Read the sibling's left child.
                                    if rb_root_black(srm) == 1 {
                                        if rb_root_black(slm) == 1 {


                                            match sr.model ensuring {
                                                owns rs: rb_at(tmp1);
                                                fact rs.model == srm;
                                            } {
                                                RbTree::Empty => {
                                                    have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                    unfold(sr);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, crm, clm) => {
                                                    have srm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(srm, sr.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), srm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                    let { right: cl, left: cr } = unfold(sr);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp1->rb_left == at(statement(1).statement(1).statement(14).entry, tmp1->rb_left) by close();
                                                    have tmp1->rb_right == at(statement(1).statement(1).statement(14).entry, tmp1->rb_right) by close();
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                },
                                            }
                                            step(); // Read the sibling's right child.
                                            match sl.model ensuring {
                                                owns ls: rb_at(tmp2);
                                                fact ls.model == slm;
                                            } {
                                                RbTree::Empty => {
                                                    have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                                    unfold(sl);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let ls = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                    have ls.model == slm by { rewrite(slm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, crm, clm) => {
                                                    have slm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(slm, sl.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), slm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                    let { right: cl, left: cr } = unfold(sl);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp2->rb_left == at(statement(1).statement(1).statement(14).statement(1).entry, tmp2->rb_left) by close();
                                                    have tmp2->rb_right == at(statement(1).statement(1).statement(14).statement(1).entry, tmp2->rb_right) by close();
                                                    let ls = fold(rb_at(tmp2), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                    have ls.model == slm by { rewrite(slm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                },
                                            }
                                            have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == 1 by {
                                                rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0) == 1 by {
                                                reveal(rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)));
                                                rewrite(rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model))); close();
                                            }
                                            have erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_inorder(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have id->rb_left == sid by close();
                                            have id->rb_right == node by close();
                                            step(); // Recolor the sibling red, preserving its parent.
                                            unfold(saved_parent_tag);
                                            have parent->__rb_parent_color == id->__rb_parent_color by { rewrite(parent, id); close(); }
                                            have (parent->__rb_parent_color & 1) == color_bit(pc) by {
                                                rewrite(parent->__rb_parent_color, id->__rb_parent_color); close();
                                            }
                                            have id->rb_left == sid by close();
                                            have id->rb_right == node by close();
                                            have sid->__rb_parent_color == address(id) by { rewrite(id, parent); close(); }
                                            have (sid->__rb_parent_color & 1) == 0 by { rewrite(sid->__rb_parent_color, address(id)); deduce(aligned(id, 8)); }
                                            have (sid->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            have sid->__rb_parent_color == address(id) + (sid->__rb_parent_color & 1) by { rewrite((sid->__rb_parent_color & 1), 0); rewrite(sid->__rb_parent_color, address(id)); close(); }
                                            let sn = fold(rb_at(sid), { model: RbTree::Node(sid, id, Color::Red, srm, slm), right: ls, left: rs });
                                            have rb_parent_is(nt.model, id) == 1 by { rewrite(id, parent); close(); }
                                            have rb_parent_is(sn.model, id) == 1 by { rewrite(sn.model, RbTree::Node(sid, id, Color::Red, srm, slm)); reveal(rb_parent_is(RbTree::Node(sid, id, Color::Red, srm, slm), id)); rewrite(rb_parent_is(RbTree::Node(sid, id, Color::Red, srm, slm), id), ((if id == id { 1 } else { 0 }) as int32)); close(); }
                                            match pc {
                                                Color::Red => {
                                                    have ctx_rb(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Color::Red, pc); close(); }
                                                    have rb_parent_consistent(plug(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0) == 1 by { rewrite(Color::Red, pc); close(); }
                                                    apply(ctx_erase_case2_right_red_exit(above, id, sid, nt.model, srm, slm, um));
                                                    have (parent->__rb_parent_color & 1) == 0 by {
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Red); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 0); close();
                                                    }
                                                    let red_flip = statement(1).statement(1).statement(14).statement(1).statement(1).entry;
                                                    have at(red_flip, parent->__rb_parent_color) == address(above) by close();
                                                    have parent->__rb_parent_color == id->__rb_parent_color by { rewrite(parent, id); close(); }
                                                    have (id->__rb_parent_color & 1) == 0 by {
                                                        rewrite(id->__rb_parent_color, parent->__rb_parent_color); close();
                                                    }
                                                    have separate(memory(id->__rb_parent_color), memory(id->rb_left)) by close();
                                                    have separate(memory(id->__rb_parent_color), memory(id->rb_right)) by close();
                                                    step(); step(); // Select the red parent and blacken it.
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(1).statement(0).footprint, memory(id->rb_left)) by {
                                                        close();
                                                    }
                                                    have id->rb_left == at(red_flip, id->rb_left) by {
                                                        preserve(memory(id->rb_left), statement(1).statement(1).statement(14).statement(1).statement(1).statement(0));
                                                    }
                                                    have id->rb_left == sid by { rewrite(id->rb_left, at(red_flip, id->rb_left)); close(); }
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(1).statement(0).footprint, memory(id->rb_right)) by {
                                                        close();
                                                    }
                                                    have id->rb_right == at(red_flip, id->rb_right) by {
                                                        preserve(memory(id->rb_right), statement(1).statement(1).statement(14).statement(1).statement(1).statement(0));
                                                    }
                                                    have id->rb_right == node by { rewrite(id->rb_right, at(red_flip, id->rb_right)); close(); }
                                                    // State the C word addition first, then its exact value.
                                                    have id->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64) by {
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64), ((at(red_flip, id->__rb_parent_color) as uint64) + 1u64) as uint64); close();
                                                    }
                                                    have parent->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64) by {
                                                        rewrite(parent->__rb_parent_color, id->__rb_parent_color);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), at(red_flip, id->__rb_parent_color)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(parent->__rb_parent_color, integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(above));
                                                        deduce(aligned(above, 8));
                                                    }
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(above) + 1); deduce(aligned(above, 8)); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have parent->__rb_parent_color == address(above) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have id->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(id->__rb_parent_color, parent->__rb_parent_color); close();
                                                    }
                                                    have ((address(above) + 1) & ~3) == address(above) by {
                                                        deduce(aligned(above, 8));
                                                    }
                                                    have (id->__rb_parent_color & ~3) == address(above) by {
                                                        rewrite(id->__rb_parent_color, address(above) + 1); close();
                                                    }
                                                    // The word under the mask is unchanged since `red_flip`, so its cast is too.
                                                    have (at(red_flip, id->__rb_parent_color) & ~3) == address(above) by {
                                                        rewrite(at(red_flip, id->__rb_parent_color), at(red_flip, parent->__rb_parent_color));
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(above)); deduce(aligned(above, 8));
                                                    }
                                                    have (id->__rb_parent_color & ~3) == (at(red_flip, id->__rb_parent_color) & ~3) by close();
                                                    have (parent->__rb_parent_color & ~3) == (at(red_flip, parent->__rb_parent_color) & ~3) by close();
                                                    have (((at(red_flip, parent->__rb_parent_color) + 1u64) as uint64) & ~3) == (at(red_flip, id->__rb_parent_color) & ~3) by {
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(above)); close();
                                                    }
                                                    have (at(red_flip, parent->__rb_parent_color) & 1) == 0 by { rewrite(at(red_flip, parent->__rb_parent_color), address(above)); deduce(aligned(above, 8)); }
                                                    have (at(red_flip, id->__rb_parent_color) & 1) == 0 by { rewrite(at(red_flip, id->__rb_parent_color), at(red_flip, parent->__rb_parent_color)); close(); }
                                                    have (((at(red_flip, id->__rb_parent_color) + 1u64) as uint64) & ~3) == (at(red_flip, parent->__rb_parent_color) & ~3) by { rewrite(at(red_flip, id->__rb_parent_color), at(red_flip, parent->__rb_parent_color)); rewrite(at(red_flip, parent->__rb_parent_color), address(above)); close(); }
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == at(red_flip, ((parent->__rb_parent_color & ~3) as (struct rb_node *))) by close();
                                                    have ((id->__rb_parent_color & ~3) as (struct rb_node *)) == at(red_flip, ((id->__rb_parent_color & ~3) as (struct rb_node *))) by close();
                                                    have at(red_flip, ((id->__rb_parent_color & ~3) as (struct rb_node *))) == above by close();
                                                    have ((id->__rb_parent_color & ~3) as (struct rb_node *)) == above by {
                                                        rewrite(((id->__rb_parent_color & ~3) as (struct rb_node *)), at(red_flip, ((id->__rb_parent_color & ~3) as (struct rb_node *)))); close();
                                                    }
                                                    let nc = fold(ctx_at(node, root), { model: Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), sibling: sn, up: u });
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model)) by { rewrite(nc.model, Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um)); reveal(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model)); rewrite(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model), plug(um, RbTree::Node(id, above, Color::Black(), RbTree::Node(sid, id, Color::Red(), srm, slm), nt.model))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(nc.model, nt.model)));
                                                        rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32));
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model) == plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model)) by {
                                                        apply(erase_flips_red_all_right_red_step(id, above, sid, slm, srm, um, nt.model)); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), plug(um, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red), nt.model))); reveal(rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red)); rewrite(rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red), RbTree::Node(sid, id, Color::Red(), srm, slm)); close();
                                                    }
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model))); rewrite(plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model)), erase_flips_red_all_result(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model));
                                                        rewrite(Color::Red, pc); close();
                                                    }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model)));
                                                        rewrite(rb_inorder(plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model))), rb_inorder(plug(Context::Right(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)));
                                                        rewrite(Color::Red, pc); close();
                                                    }
                                                    step(); // Break with a balanced whole tree.
                                                },
                                                Color::Black => {
                                                    have Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um) == Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um) by { rewrite(pc, Color::Black); close(); }
                                                    have ctx_rb(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um)); close(); }
                                                    have rb_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0) == 1 by { rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um)); close(); }
                                                    apply(ctx_erase_case2_right_black_step(above, id, sid, nt.model, srm, slm, um));
                                                    have (parent->__rb_parent_color & 1) == 1 by {
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 1); close();
                                                    }
                                                    have id->__rb_parent_color == address(above) + 1 by close();
                                                    have (id->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um)); close(); }
                                                    have erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um)); close(); }
                                                    let moving_parent_tag = fold(rb_context_tag(id, above), { color: Color::Black });
                                                    step(); // The black parent cannot absorb the deficit.
                                                    step(); // Move the deficit to its parent.
                                                    have node == parent by deduce();
                                                    unfold(moving_parent_tag);
                                                    have node == id by close();
                                                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    step(); // Decode and assign the new parent.
                                                    have parent == at(statement(1).statement(1).statement(14).statement(1).statement(1).statement(2).entry, ((node->__rb_parent_color & ~3) as (struct rb_node *))) by deduce(parent == at(statement(1).statement(1).statement(14).statement(1).statement(1).statement(2).entry, ((node->__rb_parent_color & ~3) as (struct rb_node *))));
                                                    have node == id;
                                                    have parent == above;
                                                    have id->__rb_parent_color == address(above) + (id->__rb_parent_color & 1) by {
                                                        rewrite((id->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    let parent_fold = statement(1).statement(1).statement(14).statement(1).statement(1).statement(3).entry;
                                                    have at(parent_fold, nt.model) == nt.model by close();
                                                    let sub = fold(rb_at(id), { model: RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), nt.model), right: nt, left: sn });
                                                    have sub.model == RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)) by close();
                                                    have is_rb(sub.model) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))); close(); }
                                                    have rb_root_black(sub.model) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))); close(); }
                                                    have rb_parent_is(sub.model, parent) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))); rewrite(parent, above); reveal(rb_parent_is(RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)), above)); rewrite(rb_parent_is(RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)), above), (if above == above { 1 } else { 0 }) as int32); close(); }
                                                    have ctx_rb(u.model, Nat::Succ(black_height(sub.model)), Color::Black) == 1 by { rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))); close(); }
                                                    have rb_tree_parent_consistent(plug(u.model, sub.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(u.model, sub.model))); rewrite(rb_tree_parent_consistent(plug(u.model, sub.model)), (rb_parent_consistent(plug(u.model, sub.model), 0) as int32)); close(); }
                                                    have rb_inorder(plug(u.model, sub.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)));
                                                        rewrite(rb_inorder(plug(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)))), rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(parent_fold, nt.model)))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(parent_fold, nt.model)) == erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))) by {
                                                        apply(erase_flips_red_all_right_black_step(id, above, sid, slm, srm, um, at(parent_fold, nt.model))); rewrite(erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(parent_fold, nt.model)), erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red), at(parent_fold, nt.model)))); reveal(rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red)); rewrite(rb_recolor(RbTree::Node(sid, id, Color::Black, srm, slm), Color::Red), RbTree::Node(sid, id, Color::Red(), srm, slm)); close();
                                                    }
                                                    have erase_flips_red_all_result(u.model, sub.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model)));
                                                        rewrite(erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), at(parent_fold, nt.model))), erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(parent_fold, nt.model))); close();
                                                    }

                                                    have ctx_node_is(u.model, parent) == 1 by { rewrite(u.model, um); rewrite(parent, above); close(); }
                                                    have u.model == ctx_reroot(u.model, parent) by { rewrite(u.model, um); rewrite(parent, above); close(); }
                                                    have erase_flips_red_all(u.model) == 1 by {
                                                        rewrite(u.model, um);
                                                        have erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um)) == erase_flips_red_all(um) by {
                                                            reveal(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um)));
                                                            rewrite(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um)), ((if Color::Black() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(slm) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match slm { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                                                            rewrite(rb_root_black(slm), 1);
                                                            rewrite(rb_root_black(srm), 1);
                                                            close();
                                                        }
                                                        rewrite(erase_flips_red_all(um), erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um)));
                                                        rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, srm, slm), um), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um)); rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); close();
                                                    }
                                                    if parent == 0 {
                                                        match u.model {
                                                            Context::Top => {
                                                                have is_rb_root(sub.model) == 1 by { apply(is_rb_root_from_parts(sub.model)); close(); }
                                                                have plug(u.model, sub.model) == sub.model by { rewrite(u.model, Context::Top); reveal(plug(Context::Top, sub.model)); rewrite(plug(Context::Top, sub.model), sub.model); close(); }
                                                                have erase_flips_red_all_result(u.model, sub.model) == sub.model by { rewrite(u.model, Context::Top); reveal(erase_flips_red_all_result(Context::Top, sub.model)); rewrite(erase_flips_red_all_result(Context::Top, sub.model), sub.model); close(); }
                                                                have is_rb_root(plug(u.model, sub.model)) == 1 by { rewrite(plug(u.model, sub.model), sub.model); close(); }
                                                                have plug(u.model, sub.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                                    rewrite(plug(u.model, sub.model), sub.model); rewrite(sub.model, erase_flips_red_all_result(u.model, sub.model)); close();
                                                                }
                                                                step(); step(); step(); // Null parent: skip continue and break.
                                                            },
                                                            Context::Right(uid, ugp, uc, usm, uum) => {
                                                                have ctx_node_is(Context::Right(uid, ugp, uc, usm, uum), parent) == 1 by { rewrite(Context::Right(uid, ugp, uc, usm, uum), u.model); close(); }
                                                                have parent == uid by { apply(ctx_node_is_right_identity(uid, ugp, uc, usm, uum, parent)); close(); }
                                                                let { sibling: us, up: uu } = unfold(u);
                                                                have parent != 0 by { rewrite(parent, uid); close(); }
                                                                close();
                                                            },
                                                            Context::Left(uid, ugp, uc, usm, uum) => {
                                                                have ctx_node_is(Context::Left(uid, ugp, uc, usm, uum), parent) == 1 by { rewrite(Context::Left(uid, ugp, uc, usm, uum), u.model); close(); }
                                                                have parent == uid by { apply(ctx_node_is_left_identity(uid, ugp, uc, usm, uum, parent)); close(); }
                                                                let { sibling: us, up: uu } = unfold(u);
                                                                have parent != 0 by { rewrite(parent, uid); close(); }
                                                                close();
                                                            },
                                                        }
                                                    } else {
                                                        have u.model != Context::Top by {
                                                            if u.model == Context::Top {
                                                                have ctx_node_is(Context::Top, parent) == 1 by { rewrite(Context::Top, u.model); close(); }
                                                                apply(ctx_node_is_top_null(parent));
                                                                close();
                                                            } else { close(); }
                                                        }
                                                        step(); step(); // A live parent continues with the strict child context.
                                                    }
                                                },
                                            }

                                        } else {
                                            match sr.model ensuring {
                                                owns rs: rb_at(tmp1);
                                                fact rs.model == srm;
                                            } {
                                                RbTree::Empty => {
                                                    have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                    unfold(sr);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, crm, clm) => {
                                                    have srm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(srm, sr.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), srm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                    let { right: cl, left: cr } = unfold(sr);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp1->rb_left == at(statement(1).statement(1).statement(14).entry, tmp1->rb_left) by close();
                                                    have tmp1->rb_right == at(statement(1).statement(1).statement(14).entry, tmp1->rb_right) by close();
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                },
                                            }
                                            step(); // Read the sibling's right child.
                                            match sl.model {
                                                RbTree::Empty => {
                                                    have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                                    have rb_root_black(slm) == 1 by { rewrite(slm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                    close();
                                                },
                                                RbTree::Node(iid, ip, ic, ilm, irm) => {
                                                    have slm == RbTree::Node(iid, ip, ic, ilm, irm) by { rewrite(slm, sl.model); close(); }
                                                    have not(rb_root_black(RbTree::Node(iid, ip, ic, ilm, irm)) == 1) by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), slm); close(); }
                                                    apply(outer_nonblack_node_color(iid, ip, ic, ilm, irm));
                                                    have rb_parent_is(RbTree::Node(iid, ip, ic, ilm, irm), sid) == 1 by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), slm); rewrite(sid, parent->rb_left); close(); }
                                                    apply(rb_parent_is_node_parent(iid, ip, ic, ilm, irm, sid));
                                                    have slm == RbTree::Node(iid, sid, Color::Red, ilm, irm) by { rewrite(slm, RbTree::Node(iid, ip, ic, ilm, irm)); rewrite(ip, sid); rewrite(ic, Color::Red); close(); }
                                                    have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                        rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == 1 by {
                                                        rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)));
                                                        rewrite(rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_inorder(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }

                                                    have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    have rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    apply(ctx_erase_case3_right_exit(above, id, pc, sid, iid, nt.model, srm, ilm, irm, um));

                                                    apply(ctx_rb_right_sibling(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)), um, Nat::Succ(black_height(nt.model)), Color::Black));
                                                    apply(is_rb_node_right(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)));
                                                    apply(is_rb_red_node_children_are_black(iid, sid, ilm, irm));
                                                    let { left: il, right: ir } = unfold(sl);
                                                    have tmp2 == iid;
                                                    have sibling == sid;
                                                    have (iid->__rb_parent_color & 1) == 0 by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                    unfold(saved_parent_tag);
                                                    have ((id->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == ((id->__rb_parent_color & ~3) as (struct rb_node *)) by {
                                                        rewrite(parent, id); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close(); }
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by {
                                                        rewrite(((parent->__rb_parent_color & ~3) as (struct rb_node *)), ((id->__rb_parent_color & ~3) as (struct rb_node *))); close();
                                                    }
                                                    have sid->rb_left == sibling->rb_left by {
                                                        rewrite(sid, sibling); close();
                                                    }
                                                    have iid->rb_right == tmp2->rb_right by {
                                                        rewrite(iid, tmp2); close();
                                                    }
                                                    have iid->rb_left == tmp2->rb_left by { rewrite(iid, tmp2); close(); }
                                                    let inner_inputs = region(128).entry;
                                                    let kept_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                    let kept_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                                    let kept_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, sid->rb_left)) });
                                                    let kept_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_right)) });
                                                    step(); // The red near child selects case 3.
                                                    step(); // Leave the untaken case-2 body.
                                                    step(); // Read its left child.
                                                    have tmp1 == at(inner_inputs, tmp2->rb_left) by close();
                                                    have tmp1 == at(inner_inputs, iid->rb_left) by {
                                                        rewrite(at(inner_inputs, iid->rb_left), at(inner_inputs, tmp2->rb_left)); close();
                                                    }
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Move that child under the old sibling.
                                                    have sibling->rb_right == tmp1 by deduce();
                                                    let kept_updated_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(tmp1) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Put the old sibling under the red node.
                                                    have tmp2->rb_left == sibling by deduce();
                                                    let kept_updated_near_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(sid) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Update the parent's child link.
                                                    unfold(kept_updated_near_link);
                                                    unfold(kept_updated_sibling_right);
                                                    unfold(kept_parent_tag);
                                                    unfold(kept_parent_right);
                                                    unfold(kept_sibling_left);
                                                    unfold(kept_near_right);
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                    }
                                                    have aligned(sid, 8);
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + color_bit(pc));
                                                        rewrite(at(inner_inputs, parent->__rb_parent_color), address(above) + color_bit(pc)); close();
                                                    }
                                                    have parent->rb_right == node;
                                                    have parent->rb_left == iid;
                                                    have iid->rb_left == sid;
                                                    have sid->rb_right == tmp1;
                                                    have sid->rb_left == at(inner_inputs, sid->rb_left);
                                                    have iid->rb_right == at(inner_inputs, iid->rb_right);
                                                    let first_update = region(233).exit;
                                                    match il.model ensuring {
                                                        owns first_near: rb_at(tmp1);
                                                        owns parent->rb_left;
                                                        owns parent->rb_right;
                                                        owns iid->rb_left;
                                                        owns iid->rb_right;
                                                        owns sid->rb_left;
                                                        owns sid->rb_right;
                                                        fact first_near.model == rb_reparent(ilm, sid);
                                                        fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                        fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above;
                                                        fact parent->rb_right == node;
                                                        fact parent->rb_left == iid;
                                                        fact iid->rb_left == sid;
                                                        fact sid->rb_right == tmp1;
                                                        fact sid->rb_left == at(inner_inputs, sid->rb_left);
                                                        fact iid->rb_right == at(inner_inputs, iid->rb_right);
                                                    } {
                                                        RbTree::Empty => {
                                                            have ilm == RbTree::Empty by { rewrite(ilm, il.model); close(); }
                                                            unfold(il);
                                                            step(); step(); // Select and leave the null grandchild branch.
                                                            let first_near = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have first_near.model == rb_reparent(ilm, sid) by { rewrite(ilm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, sid)); rewrite(rb_reparent(RbTree::Empty, sid), RbTree::Empty()); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, clm, crm) => {
                                                            have ilm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(ilm, il.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), ilm); close(); }
                                                            apply(outer_black_node_color(cid, cp, cc, clm, crm));
                                                            let { left: cl, right: cr } = unfold(il);
                                                            have tmp1 == cid;
                                                            step(); // Enter the nonempty grandchild update.
                                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->__rb_parent_color));
                                                            let parent_links_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(parent->rb_left) });
                                                            let parent_links_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(parent->rb_right) });
                                                            let inner_links_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(iid->rb_left) });
                                                            let inner_links_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(iid->rb_right) });
                                                            let sibling_links_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(sid->rb_left) });
                                                            let sibling_links_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(sid->rb_right) });
                                                            let unchanged_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                            step(); // Store its new black parent word.
                                                            unfold(unchanged_parent_tag);
                                                            unfold(parent_links_left);
                                                            unfold(parent_links_right);
                                                            unfold(inner_links_left);
                                                            unfold(inner_links_right);
                                                            unfold(sibling_links_left);
                                                            unfold(sibling_links_right);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();

                                                            have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                            have cid->__rb_parent_color == (address(sid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == cid, sibling == sid); }
                                                            have cid->__rb_parent_color == address(sid) + 1 by { apply(aligned_or_black_tag(sid)); rewrite(cid->__rb_parent_color, (address(sid) | 1)); close(); }
                                                            have (cid->__rb_parent_color & 1) == 1 by {
                                                                have (address(sid) & 7u64) == 0u64 by { close(); }
                                                                apply(click::integer::uint64_mask_subset(address(sid), 7u64, 1u64));
                                                                rewrite(cid->__rb_parent_color, (address(sid) | 1));
                                                                apply(sets_low_parent_bit(address(sid)));
                                                            }
                                                            have cid->__rb_parent_color == address(sid) + (cid->__rb_parent_color & 1) by { close(); }
                                                            have (cid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                            let first_near = fold(rb_at(tmp1), { model: RbTree::Node(cid, sid, Color::Black, clm, crm), left: cl, right: cr });
                                                            have first_near.model == rb_reparent(ilm, sid) by { rewrite(ilm, RbTree::Node(cid, cp, cc, clm, crm)); rewrite(cc, Color::Black); reveal(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), sid)); rewrite(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), sid), RbTree::Node(cid, sid, Color::Black(), clm, crm)); close(); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                            have parent->rb_right == node by { close(); }
                                                            have parent->rb_left == iid by { close(); }
                                                            have iid->rb_left == sid by { close(); }
                                                            have sid->rb_right == tmp1 by { close(); }
                                                            have sid->rb_left == at(inner_inputs, sid->rb_left) by { close(); }
                                                            have iid->rb_right == at(inner_inputs, iid->rb_right) by { close(); }
                                                        },
                                                    }
                                                    let callback_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                    let callback_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(tmp1) });
                                                    let callback_new_sibling_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(sid) });
                                                    let callback_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_right)) });
                                                    step(); // The augmentation callback preserves tree fields.
                                                    step(); step(); // Select the new sibling and far child for case 4.
                                                    have tmp1 == sid;
                                                    have sibling == iid;
                                                    have parent->rb_right == node by close();
                                                    have iid->rb_left == sid by close();
                                                    unfold(callback_near_right);
                                                    unfold(callback_new_sibling_link);
                                                    have sid->rb_left == at(inner_inputs, sid->rb_left) by close();
                                                    let outer_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                                    let outer_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, sid->rb_left)) });
                                                    let outer_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(sid) });
                                                    step(); // Read the near child.
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                    let outer_updated_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(tmp2) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                    have sibling->rb_right == parent by deduce();
                                                    let outer_updated_sibling_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(parent) });
                                                    step(); // Blacken the far child.
                                                    unfold(outer_updated_sibling_link);
                                                    unfold(outer_updated_parent_left);
                                                    unfold(outer_parent_right);
                                                    unfold(outer_near_left);
                                                    unfold(callback_parent_tag);
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                    }
                                                    have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                    have sid->__rb_parent_color == (address(iid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == sid, sibling == iid); }
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + color_bit(pc));
                                                        rewrite(at(inner_inputs, parent->__rb_parent_color), address(above) + color_bit(pc)); close();
                                                    }
                                                    have parent->rb_right == node by close();
                                                    have parent->rb_left == tmp2 by close();
                                                    have sibling->rb_right == parent by close();
                                                    have iid->rb_right == parent by { close(); }
                                                    have sibling->rb_left == tmp1;
                                                    have iid->rb_left == sid by { close(); }
                                                    have id->rb_right == node by { deduce(parent->rb_right == node, parent == id); }
                                                    have aligned(iid, 8) by close();
                                                    have sid->__rb_parent_color == address(iid) + 1 by {
                                                        apply(aligned_or_black_tag(iid)); rewrite(sid->__rb_parent_color, (address(iid) | 1)); close();
                                                    }
                                                    have (sid->__rb_parent_color & 1) == 1 by {
                                                        have (address(iid) & 7u64) == 0u64 by { close(); }
                                                        apply(click::integer::uint64_mask_subset(address(iid), 7u64, 1u64));
                                                        rewrite(sid->__rb_parent_color, (address(iid) | 1));
                                                        apply(sets_low_parent_bit(address(iid)));
                                                    }
                                                    have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by {
                                                        reveal(color_bit(Color::Black));
                                                        rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    have sid->__rb_parent_color == address(iid) + (sid->__rb_parent_color & 1) by {
                                                        rewrite((sid->__rb_parent_color & 1), 1); close();
                                                    }
                                                    have ((sid->__rb_parent_color & ~3) as (struct rb_node *)) == iid by close();
                                                    let kept_far_tag = fold(rb_context_tag(sid, iid), { color: Color::Black });
                                                    match ir.model ensuring {
                                                        owns near: rb_at(tmp2);
                                                        owns iid->rb_left;
                                                        owns iid->rb_right;
                                                        fact near.model == rb_reparent(irm, parent);
                                                        fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                        fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above;
                                                        fact parent->rb_right == node;
                                                        fact parent->rb_left == tmp2;
                                                        fact iid->rb_right == parent;
                                                        fact iid->rb_left == sid;
                                                    } {
                                                        RbTree::Empty => {
                                                            have irm == RbTree::Empty by { rewrite(irm, ir.model); close(); }
                                                            unfold(ir);
                                                            have tmp2 == 0;
                                                            step(); step(); // Select and complete the empty C arm.
                                                            let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                            have near.model == rb_reparent(irm, parent) by { rewrite(irm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                        },
                                                        RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                            have irm == RbTree::Node(nid, np, nc, nlm, nrm) by { rewrite(irm, ir.model); close(); }
                                                            let { left: nl, right: nr } = unfold(ir);
                                                            have tmp2 == nid;
                                                            have tmp2 != 0;
                                                            have separate(memory(sibling->rb_right), memory(tmp2->__rb_parent_color));
                                                            have separate(memory(iid->rb_right), memory(tmp2->__rb_parent_color)) by { rewrite(iid, sibling); close(); }
                                                            have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                            step(); // Select the nonempty near-child parent update.
                                                            have separate(memory(parent->__rb_parent_color), memory(tmp2->__rb_parent_color));
                                                            let near_call_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(sid) });
                                                            let near_call_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(parent) });
                                                            let unchanged_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                            step(rb_set_parent);
                                                            unfold(unchanged_parent_tag);
                                                            unfold(near_call_left);
                                                            unfold(near_call_right);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();

                                                            have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                            }
                                                            have tmp2->__rb_parent_color == (color_bit(nc) | address(parent)) by { rewrite(tmp2->__rb_parent_color, ((at(statement(1).statement(1).statement(19).entry, tmp2->__rb_parent_color) & 1) | address(parent))); rewrite((at(statement(1).statement(1).statement(19).entry, tmp2->__rb_parent_color) & 1), color_bit(nc)); close(); }
                                                            apply(aligned_parent_color_word(parent, nc));
                                                            have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent))); close();
                                                            }
                                                            have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                if color_bit(nc) == 0 { rewrite(color_bit(nc), 0); have aligned(parent, 2) by deduce(aligned(parent, 8)); close(); } else { apply(color_bit_nonzero_is_one(nc)); rewrite(color_bit(nc), 1); deduce(aligned(parent, 8)); }
                                                            }
                                                            have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1) by { rewrite((tmp2->__rb_parent_color & 1), color_bit(nc)); close(); }
                                                            let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), left: nl, right: nr });
                                                            have near.model == rb_reparent(irm, parent) by { rewrite(irm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                            have id->rb_right == node;
                                                            have parent->rb_right == node;
                                                            have parent->rb_left == tmp2 by { close(); }
                                                            have iid->rb_right == parent by close();
                                                            have sibling->rb_right == parent by { rewrite(sibling, iid); close(); }
                                                            have iid->rb_left == sid by { close(); }
                                                        },
                                                    }
                                                    unfold(kept_far_tag);
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(parent->__rb_parent_color, at(inner_inputs, parent->__rb_parent_color)); close(); }
                                                    have u.model == um by close();
                                                    apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, pc));
                                                    have parent->rb_right == node by close();
                                                    have parent->rb_left == tmp2 by close();
                                                    have iid->rb_right == parent by close();
                                                    have iid->rb_left == sid by close();
                                                    have sid->__rb_parent_color == address(iid) + 1 by close();
                                                    have (sid->__rb_parent_color & 1) == 1 by close();
                                                    have sid->__rb_parent_color == address(iid) + (sid->__rb_parent_color & 1) by close();
                                                    have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by close();
                                                    have ((sid->__rb_parent_color & ~3) as (struct rb_node *)) == iid by close();
                                                    apply(rb_reparent_parent_is(ilm, sid));
                                                    unfold(callback_sibling_right);
                                                    unfold(outer_sibling_left);
                                                    have sid->rb_right == at(first_update, tmp1) by close();
                                                    have sid->rb_left == at(inner_inputs, sid->rb_left) by close();
                                                    let far_tree = fold(rb_at(sid), { model: RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), left: rs, right: first_near });
                                                    apply(rb_parent_is_node_of(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)));
                                                    fold(rb_child_links(iid, sid, parent));
                                                    fold(rb_child_links(parent, tmp2, node));
                                                    let outer_rotation = statement(1).statement(1).statement(20).entry;
                                                    apply(ctx_node_is_identity(u.model, above));
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    let { after: u } = step(__rb_rotate_set_parents, { c: u });
                                                    have parent->__rb_parent_color == (address(sibling) + 1) by deduce(parent->__rb_parent_color == (address(sibling) + 1));
                                                    step(); // The augmentation callback preserves the tree resources.
                                                    unfold(rb_child_links(iid, sid, parent));
                                                    unfold(rb_child_links(parent, tmp2, node));
                                                    have sibling->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color);
                                                    have iid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                    have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color) by { rewrite(iid->__rb_parent_color, sibling->__rb_parent_color); close(); }
                                                    have iid->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(iid->__rb_parent_color, at(outer_rotation, parent->__rb_parent_color)); close(); }
                                                    have (iid->__rb_parent_color & 1) == color_bit(pc) by {
                                                        rewrite(iid->__rb_parent_color, address(above) + color_bit(pc));
                                                        apply(aligned_parent_color_bit(above, pc)); close();
                                                    }
                                                    have iid->__rb_parent_color == address(above) + (iid->__rb_parent_color & 1) by { rewrite((iid->__rb_parent_color & 1), color_bit(pc)); close(); }
                                                    have parent->__rb_parent_color == address(iid) + 1;
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(iid) + 1); deduce(aligned(iid, 8)); }
                                                    have parent->__rb_parent_color == address(iid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have iid->rb_right == parent by close();
                                                    have iid->rb_left == sid by close();
                                                    let rotated_up = fold(ctx_at(parent, root), { model: Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), sibling: far_tree, up: u });
                                                    have ctx_node_is(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), iid) == 1 by { reveal(ctx_node_is(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), iid)); rewrite(ctx_node_is(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), iid), ((if iid == iid { 1 } else { 0 }) as int32)); close(); }
                                                    apply(ctx_reroot_fixed(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), iid));
                                                    have near.model == rb_reparent(irm, id) by { rewrite(id, parent); close(); }
                                                    apply(rb_reparent_parent_is(irm, id));
                                                    have parent->rb_right == node by close();
                                                    have parent->rb_left == tmp2 by close();
                                                    let nc = fold(ctx_at(node, root), { model: Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um)), sibling: near, up: rotated_up });
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))) by { rewrite(nc.model, Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um))); reveal(plug(Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um)), nt.model)); rewrite(plug(Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um)), nt.model), plug(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black(), srm, rb_reparent(ilm, sid)), um), RbTree::Node(id, iid, Color::Black(), rb_reparent(irm, id), nt.model))); reveal(plug(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))); rewrite(plug(Context::Right(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), um), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black(), srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black(), rb_reparent(irm, id), nt.model)))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); close(); }
                                                    apply(erase_flips_red_all_right_inner_result(id, above, pc, sid, iid, ilm, irm, srm, um, nt.model));
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); rewrite(plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))), erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)), um), nt.model)); rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); rewrite(rb_inorder(plug(um, RbTree::Node(iid, above, pc, RbTree::Node(sid, iid, Color::Black, srm, rb_reparent(ilm, sid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))), rb_inorder(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, RbTree::Node(iid, sid, Color::Red, ilm, irm)), um), nt.model))); rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    step(); // Break after both rotations with a balanced whole tree.
                                                },
                                            }
                                        }
                                    } else {
                                            unfold(saved_parent_tag);
                                        match sr.model {
                                            RbTree::Empty => {
                                                have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                have rb_root_black(srm) == 1 by { rewrite(srm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                close();
                                            },
                                            RbTree::Node(rid, rp, rc, rlm, rrm) => {
                                                have srm == RbTree::Node(rid, rp, rc, rlm, rrm);
                                                have not(rb_root_black(RbTree::Node(rid, rp, rc, rlm, rrm)) == 1);
                                                apply(outer_nonblack_node_color(rid, rp, rc, rlm, rrm));
                                                have rb_parent_is(RbTree::Node(rid, rp, rc, rlm, rrm), sid) == 1;
                                                apply(rb_parent_is_node_parent(rid, rp, rc, rlm, rrm, sid));
                                                have srm == RbTree::Node(rid, sid, Color::Red, rlm, rrm) by { rewrite(srm, RbTree::Node(rid, rp, rc, rlm, rrm)); rewrite(rp, sid); rewrite(rc, Color::Red); close(); }
                                                have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                    rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == 1 by {
                                                    rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0) == 1 by {
                                                    reveal(rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)));
                                                    rewrite(rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model))); close();
                                                }
                                                have erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                    rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_inorder(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                    rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }

                                                have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                have rb_parent_consistent(plug(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                apply(ctx_erase_case4_right_exit(above, id, pc, sid, rid, nt.model, slm, rlm, rrm, um));
                                                let { left: rl, right: rr } = unfold(sr);
                                                have tmp1 == rid;
                                                have sibling == sid;
                                                have (rid->__rb_parent_color & 1) == 0 by { rewrite((rid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                have parent->__rb_parent_color == address(above) + color_bit(pc);
                                                have parent->rb_right == node;
                                                have sibling->rb_left == tmp1;
                                                have sid->rb_left == sibling->rb_left by { rewrite(sid, sibling); close(); }
                                                have sid->rb_left == rid by {
                                                    rewrite(sid->rb_left, sibling->rb_left); rewrite(sibling->rb_left, tmp1); close();
                                                }
                                                have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                have rid->rb_left == tmp1->rb_left by { rewrite(rid, tmp1); close(); }
                                                have rid->rb_right == tmp1->rb_right by { rewrite(rid, tmp1); close(); }
                                                let direct_far_left = fold(rb_saved_link(&rid->rb_left), { model: RbSavedLink::Link(rid->rb_left) });
                                                let direct_far_right = fold(rb_saved_link(&rid->rb_right), { model: RbSavedLink::Link(rid->rb_right) });
                                                have sid->rb_right == sibling->rb_right by { rewrite(sid, sibling); close(); }
                                                let outer_inputs = statement(1).statement(1).statement(14).entry;
                                                let direct_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                let direct_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                                let direct_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(rid) });
                                                step(); // Select the red far-child branch.
                                                step(); // Leave the untaken cases-2/3 body.
                                                step(); // Read the near child.
                                                have tmp2 == at(outer_inputs, sibling->rb_right) by close();
                                                have tmp2 == at(outer_inputs, sid->rb_right) by {
                                                    rewrite(at(outer_inputs, sid->rb_right), at(outer_inputs, sibling->rb_right)); close();
                                                }
                                                step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                let direct_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(tmp2) });
                                                step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                have sibling->rb_right == parent by deduce();
                                                have sid->rb_right == parent by { rewrite(sid, sibling); close(); }
                                                let direct_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(parent) });
                                                step(); // Reparent and blacken the far child.
                                                have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                have rid->__rb_parent_color == (address(sid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == rid, sibling == sid); }
                                                have aligned(sid, 8) by close();
                                                apply(aligned_parent_word_from_bit(sid, 1));
                                                have rid->__rb_parent_color == address(sid) + 1 by {
                                                    rewrite(rid->__rb_parent_color, (address(sid) | 1)); close();
                                                }
                                                have (rid->__rb_parent_color & 1) == 1 by {
                                                    have (address(sid) & 7u64) == 0u64 by { close(); }
                                                    apply(click::integer::uint64_mask_subset(address(sid), 7u64, 1u64));
                                                    rewrite(rid->__rb_parent_color, (address(sid) | 1));
                                                    apply(sets_low_parent_bit(address(sid)));
                                                }
                                                have (rid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                have rid->__rb_parent_color == address(sid) + (rid->__rb_parent_color & 1) by close();
                                                have ((rid->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                unfold(direct_far_left);
                                                unfold(direct_far_right);
                                                let far_tree = fold(rb_at(rid), { model: RbTree::Node(rid, sid, Color::Black, rlm, rrm), left: rl, right: rr });
                                                match sl.model ensuring {
                                                    owns near: rb_at(tmp2);
                                                    fact near.model == rb_reparent(slm, parent);
                                                } {
                                                    RbTree::Empty => {
                                                        have slm == RbTree::Empty;
                                                        unfold(sl);
                                                        have tmp2 == 0;
                                                        step(); step(); // Select and complete the empty C arm.
                                                        let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                        have near.model == rb_reparent(slm, parent);
                                                    },
                                                    RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                        have slm == RbTree::Node(nid, np, nc, nlm, nrm);
                                                        let { left: nl, right: nr } = unfold(sl);
                                                        have tmp2 == nid;
                                                        have tmp2 != 0;
                                                        have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                        step(); // Select the nonempty near-child parent update.
                                                        step(rb_set_parent);
                                                        have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                            deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                        }
                                                        have tmp2->__rb_parent_color == (color_bit(nc) | address(parent));
                                                        have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                            rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent)));
                                                            apply(aligned_parent_color_word(parent, nc)); close();
                                                        }
                                                        have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                            rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                            apply(aligned_parent_color_bit(parent, nc)); close();
                                                        }
                                                        have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1);
                                                        let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), left: nl, right: nr });
                                                        have near.model == rb_reparent(slm, parent) by { rewrite(slm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                    },
                                                }
                                                unfold(direct_parent_tag);
                                                unfold(direct_parent_right);
                                                unfold(direct_parent_left);
                                                unfold(direct_sibling_left);
                                                unfold(direct_sibling_right);
                                                have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                    rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                    rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                }
                                                have u.model == um by close();
                                                apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, pc));
                                                apply(rb_parent_is_node_of(rid, sid, Color::Black, rlm, rrm));
                                                fold(rb_child_links(sid, rid, parent));
                                                fold(rb_child_links(parent, tmp2, node));
                                                apply(ctx_node_is_identity(u.model, above));
                                                let { after: u } = step(__rb_rotate_set_parents, { c: u });
                                                have parent->__rb_parent_color == (address(sibling) + 1) by deduce(parent->__rb_parent_color == (address(sibling) + 1));
                                                step(); // The augmentation callback preserves the tree resources.
                                                unfold(rb_child_links(sid, rid, parent));
                                                unfold(rb_child_links(parent, tmp2, node));
                                                have sibling->__rb_parent_color == at(statement(1).statement(1).statement(20).entry, parent->__rb_parent_color);
                                                have sid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                have sid->__rb_parent_color == at(statement(1).statement(1).statement(20).entry, parent->__rb_parent_color);
                                                have sid->__rb_parent_color == address(above) + color_bit(pc);
                                                have (sid->__rb_parent_color & 1) == color_bit(pc) by {
                                                    rewrite(sid->__rb_parent_color, address(above) + color_bit(pc));
                                                    apply(aligned_parent_color_bit(above, pc)); close();
                                                }
                                                have sid->__rb_parent_color == address(above) + (sid->__rb_parent_color & 1);
                                                have parent->__rb_parent_color == address(sid) + 1;
                                                have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(sid) + 1); deduce(aligned(sid, 8)); }
                                                have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1);
                                                have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                have sid->rb_right == parent by close();
                                                have sid->rb_left == rid by close();
                                                let rotated_up = fold(ctx_at(parent, root), { model: Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sibling: far_tree, up: u });
                                                have ctx_node_is(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid) == 1 by { reveal(ctx_node_is(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid)); rewrite(ctx_node_is(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid), ((if sid == sid { 1 } else { 0 }) as int32)); close(); }
                                                apply(ctx_reroot_fixed(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid));
                                                have near.model == rb_reparent(slm, id);
                                                apply(rb_reparent_parent_is(slm, id));
                                                have parent->rb_right == node by close();
                                                have parent->rb_left == tmp2 by close();
                                                let nc = fold(ctx_at(node, root), { model: Context::Right(id, sid, Color::Black, rb_reparent(slm, id), Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), sibling: near, up: rotated_up });
                                                have plug(nc.model, nt.model) == plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model))) by { rewrite(nc.model, Context::Right(id, sid, Color::Black, rb_reparent(slm, id), Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um))); reveal(plug(Context::Right(id, sid, Color::Black, rb_reparent(slm, id), Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), nt.model)); rewrite(plug(Context::Right(id, sid, Color::Black, rb_reparent(slm, id), Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), nt.model), plug(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black(), rlm, rrm), um), RbTree::Node(id, sid, Color::Black(), rb_reparent(slm, id), nt.model))); reveal(plug(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model))); rewrite(plug(Context::Right(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model)), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black(), rlm, rrm), RbTree::Node(id, sid, Color::Black(), rb_reparent(slm, id), nt.model)))); close(); }
                                                have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model)))); close(); }
                                                have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model)))); close(); }
                                                have erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), nt.model) == plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model))) by { reveal(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), nt.model)); rewrite(erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black(), rlm, rrm), RbTree::Node(id, sid, Color::Black(), rb_reparent(slm, id), nt.model)))); close(); }
                                                have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model)))); rewrite(plug(um, RbTree::Node(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), RbTree::Node(id, sid, Color::Black, rb_reparent(slm, id), nt.model))), erase_flips_red_all_result(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(rid, sid, Color::Red, rlm, rrm), slm), um), nt.model)); rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty));
                                                step(); // Break with a balanced context around the unchanged focus.

                                            },
                                        }
                                    }


                                },
                                Color::Red => {
                                    have at(iteration, c.model) == c.model by { close(); }
                                    have at(iteration, c.model) == Context::Right(id, above, pc, sm, um) by { rewrite(at(iteration, c.model), c.model); close(); }
                                    let { sibling: s, up: u } = unfold(c);
                                    let saved_red_parent_tag = fold(rb_context_tag(id, above), { color: pc });
                                    have aligned(id, 8) by { rewrite(id, parent); close(); }
                                    have rb_parent_is(RbTree::Node(sid, sp, sc, srm, slm), id) == 1 by {
                                        rewrite(RbTree::Node(sid, sp, sc, srm, slm), sm); rewrite(id, parent); close();
                                    }
                                    apply(rb_parent_is_node_parent(sid, sp, sc, srm, slm, id));
                                    have s.model == RbTree::Node(sid, id, Color::Red, srm, slm) by {
                                        rewrite(s.model, sm); rewrite(sm, RbTree::Node(sid, sp, sc, srm, slm));
                                        rewrite(sp, id); rewrite(sc, Color::Red); close();
                                    }
                                    have sm == RbTree::Node(sid, id, Color::Red, srm, slm) by {
                                        rewrite(sm, RbTree::Node(sid, sp, sc, srm, slm)); rewrite(sp, id); rewrite(sc, Color::Red); close();
                                    }
                                    have at(iteration, c.model) == Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Red, srm, slm), um) by {
                                        rewrite(at(iteration, c.model), Context::Right(id, above, pc, sm, um)); rewrite(sm, RbTree::Node(sid, id, Color::Red, srm, slm)); close();
                                    }
                                    let { right: sl, left: sr } = unfold(s);
                                    step(); // Read the right child, which is the focus.
                                    let focus_split = region(6).exit;
                                    match t.model ensuring {
                                        owns nt: rb_at(node);
                                        fact nt.model == at(focus_split, t.model);
                                    } {
                                        RbTree::Empty => {
                                            have at(focus_split, t.model) == t.model by { close(); }
                                            have at(focus_split, t.model) == RbTree::Empty by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            unfold(t);
                                            step(); // The right child equals the null focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Empty });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Empty); rewrite(at(focus_split, t.model), RbTree::Empty); close(); }
                                        },
                                        RbTree::Node(tid, tp, tc, trm, tlm) => {
                                            have at(focus_split, t.model) == t.model by { close(); }
                                            have at(focus_split, t.model) == RbTree::Node(tid, tp, tc, trm, tlm) by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            let { right: tl, left: tr } = unfold(t);
                                            step(); // The right child equals the current focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Node(tid, tp, tc, trm, tlm), right: tl, left: tr });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Node(tid, tp, tc, trm, tlm)); rewrite(at(focus_split, t.model), RbTree::Node(tid, tp, tc, trm, tlm)); close(); }
                                        },
                                    }
                                    step(); // Read the left sibling on the mirrored C arm.
                                    have at(iteration, id->rb_left) == sid by close();
                                    have parent->rb_left == at(iteration, id->rb_left) by { rewrite(parent, id); close(); }
                                    have sibling == parent->rb_left by close();
                                    have parent->rb_left == sid by close();
                                    have sibling == sid by close();
                                    have is_rb(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_root_black(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_parent_is(nt.model, parent) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }

                                    have ctx_rb(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Red, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Red, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    apply(ctx_erase_case1_right_parent_black(above, id, pc, sid, srm, slm, um, Nat::Succ(black_height(nt.model))));
                                    have Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um) == at(iteration, c.model) by { rewrite(at(iteration, c.model), Context::Right(id, above, pc, RbTree::Node(sid, id, Color::Red, srm, slm), um)); rewrite(pc, Color::Black); close(); }
                                    have ctx_rb(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                        rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_tree_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model)) == 1 by {
                                        rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model), 0) == 1 by {
                                        reveal(rb_tree_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model)));
                                        rewrite(rb_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model))); close();
                                    }
                                    have erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                        rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                        rewrite(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    match sl.model {
                                        RbTree::Empty => {
                                            have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                            have erase_flips_red_all(at(iteration, c.model)) == 0 by { rewrite(at(iteration, c.model), Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um)); rewrite(slm, RbTree::Empty); reveal(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Empty), um))); rewrite(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Empty), um)), ((if Color::Red() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(RbTree::Empty()) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match RbTree::Empty() { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32)); close(); }
                                            have not(erase_flips_red_all(at(iteration, c.model)) == 1) by { rewrite(erase_flips_red_all(at(iteration, c.model)), 0); close(); }
                                            close();
                                        },
                                        RbTree::Node(zid, zp, zc, zlm, zrm) => {
                                            have slm == RbTree::Node(zid, zp, zc, zlm, zrm) by { rewrite(slm, sl.model); close(); }
                                            have zc == Color::Black by {
                                                if zc == Color::Black { close(); } else {
                                                    have erase_flips_red_all(at(iteration, c.model)) == 0 by { rewrite(at(iteration, c.model), Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, slm), um)); rewrite(slm, RbTree::Node(zid, zp, zc, zlm, zrm)); reveal(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, zp, zc, zlm, zrm)), um))); rewrite(erase_flips_red_all(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, zp, zc, zlm, zrm)), um)), ((if Color::Red() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(RbTree::Node(zid, zp, zc, zlm, zrm)) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match RbTree::Node(zid, zp, zc, zlm, zrm) { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32)); close(); }
                                                    have not(erase_flips_red_all(at(iteration, c.model)) == 1) by { rewrite(erase_flips_red_all(at(iteration, c.model)), 0); close(); }
                                                    close();
                                                }
                                            }
                                            have rb_parent_is(RbTree::Node(zid, zp, zc, zlm, zrm), sid) == 1 by { rewrite(RbTree::Node(zid, zp, zc, zlm, zrm), slm); rewrite(sid, parent->rb_left); close(); }
                                            apply(rb_parent_is_node_parent(zid, zp, zc, zlm, zrm, sid));
                                            have slm == RbTree::Node(zid, sid, Color::Black, zlm, zrm) by { rewrite(slm, RbTree::Node(zid, zp, zc, zlm, zrm)); rewrite(zp, sid); rewrite(zc, Color::Black); close(); }
                                            have ctx_rb(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                            have rb_parent_consistent(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                            apply(ctx_erase_case1_right_step(above, id, sid, nt.model, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm), um));
                                            have rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id) == RbTree::Node(zid, id, Color::Black, zlm, zrm) by { reveal(rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); rewrite(rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id), RbTree::Node(zid, id, Color::Black(), zlm, zrm)); close(); }
                                            have ctx_rb(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have rb_parent_consistent(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model)) == rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model)) by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have sibling == sid by { close(); }
                                            have parent->rb_left == sid by { close(); }
                                            have aligned(sid, 8) by { close(); }
                                            have (sid->__rb_parent_color & 1) == 0 by { rewrite((sid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            unfold(saved_red_parent_tag);
                                            have parent->__rb_parent_color == id->__rb_parent_color by { rewrite(parent, id); close(); }
                                            have (parent->__rb_parent_color & 1) == color_bit(pc) by close();
                                            have (parent->__rb_parent_color & 1) == 1 by { rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have parent->__rb_parent_color == address(above) + 1 by { rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                            have parent->__rb_parent_color == address(above) + color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have u.model == um by { close(); }
                                            apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, Color::Black));
                                            have sid->rb_left == parent->rb_left->rb_left by close();
                                            let far_link = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(parent->rb_left->rb_left) });
                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                            let red_parent_tag = fold(rb_context_tag(parent, above), { color: Color::Black });
                                            let red_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                            step(); // Enter case 1 for the red sibling.
                                            step(); // Read its near child.
                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child under the parent.
                                            have parent->rb_left == tmp1 by deduce(parent == id);
                                            let red_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(tmp1) });
                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the old sibling.
                                            have sibling->rb_right == parent by deduce();
                                            let red_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(parent) });
                                            let { left: zl, right: zr } = unfold(sl);
                                            have tmp1 == zid by close();
                                            have separate(memory(tmp1->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            have separate(memory(tmp1->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            step(rb_set_parent_color); // Set the near child's black parent word.
                                            have separate(statement(1).statement(1).statement(12).statement(3).footprint, memory(tmp1->rb_left)) by {
                                                close();
                                            }
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(12).statement(3).entry, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(12).statement(3));
                                            }
                                            have separate(statement(1).statement(1).statement(12).statement(3).footprint, memory(tmp1->rb_right)) by {
                                                close();
                                            }
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(12).statement(3).entry, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(12).statement(3));
                                            }
                                            have tmp1 == zid by { close(); }
                                            have tmp1->__rb_parent_color == (address(parent) | 1) by deduce(tmp1->__rb_parent_color == (address(parent) | 1));
                                            have zid->__rb_parent_color == (address(id) | 1) by { deduce(tmp1->__rb_parent_color == (address(parent) | 1), tmp1 == zid, parent == id); }
                                            have zid->__rb_parent_color == address(id) + 1 by { apply(aligned_or_black_tag(id)); rewrite(zid->__rb_parent_color, (address(id) | 1)); close(); }
                                            have (zid->__rb_parent_color & 1) == 1 by {
                                                have (address(id) & 7u64) == 0u64 by { close(); }
                                                apply(click::integer::uint64_mask_subset(address(id), 7u64, 1u64));
                                                rewrite(zid->__rb_parent_color, (address(id) | 1));
                                                apply(sets_low_parent_bit(address(id)));
                                            }
                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have zid->__rb_parent_color == address(id) + (zid->__rb_parent_color & 1) by { close(); }
                                            let kept_near_tag = fold(rb_context_tag(tmp1, id), { color: Color::Black });
                                            unfold(red_parent_left);
                                            unfold(red_parent_right);
                                            unfold(red_sibling_right);
                                            unfold(red_parent_tag);
                                            have parent->__rb_parent_color == address(above) + 1 by {
                                                rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                            }
                                            have parent->rb_left == zid by { close(); }
                                            have parent->rb_right == node by { close(); }
                                            have sid->rb_right == parent by { close(); }
                                            fold(rb_written_right_link(sid, parent));
                                            fold(rb_child_links(parent, zid, node));
                                            have separate(u, memory(tmp1->rb_left)) by close();
                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            have separate(memory(sibling->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            have separate(u, memory(tmp1->rb_right)) by close();
                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            have separate(memory(sibling->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            let red_rotation = statement(1).statement(1).statement(12).statement(4).entry;
                                            have separate(memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_left)) by close();
                                            have separate(memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_right)) by close();
                                            apply(ctx_node_is_identity(u.model, above));
                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                            let { after: u_after } = step(__rb_rotate_set_parents, { c: u });
                                            have parent->__rb_parent_color == address(sibling) by deduce(parent->__rb_parent_color == address(sibling));
                                            have contains((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_left as (uint64 *))[0]), statement(1).statement(1).statement(12).statement(4).footprint) by close();
                                            apply(separation::separate_star(at(red_rotation, u), memory(parent->__rb_parent_color), memory(tmp1->rb_left)));
                                            apply(separation::separate_star(at(red_rotation, u) * memory(parent->__rb_parent_color), memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_left)));
                                            apply(separation::contains_refl(memory(tmp1->rb_left)));
                                            apply(separation::separate_restrict((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_left), statement(1).statement(1).statement(12).statement(4).footprint, memory(tmp1->rb_left)));
                                            have tmp1->rb_left == at(red_rotation, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(12).statement(4));
                                            }
                                            have contains((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_left as (uint64 *))[0]), statement(1).statement(1).statement(12).statement(4).footprint) by close();
                                            apply(separation::separate_star(at(red_rotation, u), memory(parent->__rb_parent_color), memory(tmp1->rb_right)));
                                            apply(separation::separate_star(at(red_rotation, u) * memory(parent->__rb_parent_color), memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_right)));
                                            apply(separation::contains_refl(memory(tmp1->rb_right)));
                                            apply(separation::separate_restrict((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_left as (uint64 *))[0]), memory(tmp1->rb_right), statement(1).statement(1).statement(12).statement(4).footprint, memory(tmp1->rb_right)));
                                            have tmp1->rb_right == at(red_rotation, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(12).statement(4));
                                            }
                                            step(); // The callback preserves all tree resources.
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(12).statement(5).entry, tmp1->rb_left) by close();
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(12).statement(5).entry, tmp1->rb_right) by close();
                                            unfold(far_link);
                                            unfold(rb_written_right_link(sid, parent));
                                            unfold(rb_child_links(parent, zid, node));
                                            have sibling->__rb_parent_color == at(red_rotation, parent->__rb_parent_color) by { close(); }
                                            have sid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                            have sid->__rb_parent_color == at(red_rotation, parent->__rb_parent_color) by { rewrite(sid->__rb_parent_color, sibling->__rb_parent_color); close(); }
                                            have sid->__rb_parent_color == address(above) + 1 by { rewrite(sid->__rb_parent_color, at(red_rotation, parent->__rb_parent_color)); close(); }
                                            have (sid->__rb_parent_color & 1) == 1 by { rewrite(sid->__rb_parent_color, address(above) + 1); deduce(aligned(above, 8)); }
                                            have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have sid->__rb_parent_color == address(above) + (sid->__rb_parent_color & 1) by { rewrite((sid->__rb_parent_color & 1), 1); close(); }
                                            have parent->__rb_parent_color == address(sibling) by { close(); }
                                            have parent->__rb_parent_color == address(sid) by { rewrite(sid, sibling); close(); }
                                            have (parent->__rb_parent_color & 1) == 0 by { rewrite(parent->__rb_parent_color, address(sid)); deduce(aligned(sid, 8)); }
                                            have (parent->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 0); close(); }
                                            have sid->rb_right == parent by { close(); }
                                            have sid->rb_left == at(statement(1).statement(1).statement(12).entry, parent->rb_left->rb_left) by close();
                                            let red_up = fold(ctx_at(parent, root), { model: Context::Right(sid, above, Color::Black, srm, um), sibling: sr, up: u_after });
                                            have ctx_node_is(Context::Right(sid, above, Color::Black, srm, um), sid) == 1 by { reveal(ctx_node_is(Context::Right(sid, above, Color::Black, srm, um), sid)); rewrite(ctx_node_is(Context::Right(sid, above, Color::Black, srm, um), sid), ((if sid == sid { 1 } else { 0 }) as int32)); close(); }
                                            apply(ctx_reroot_fixed(Context::Right(sid, above, Color::Black, srm, um), sid));
                                            have separate(memory(*(&sibling)), memory(tmp1->rb_left)) by close();
                                            have separate(memory(*(&sibling)), memory(tmp1->rb_right)) by close();
                                            step(); // The near node becomes the new sibling.
                                            have separate(statement(1).statement(1).statement(12).statement(6).footprint, memory(tmp1->rb_left)) by {
                                                close();
                                            }
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(12).statement(6).entry, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(12).statement(6));
                                            }
                                            have separate(statement(1).statement(1).statement(12).statement(6).footprint, memory(tmp1->rb_right)) by {
                                                close();
                                            }
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(12).statement(6).entry, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(12).statement(6));
                                            }
                                            have sibling == zid by { close(); }
                                            let red_deficit_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                            unfold(kept_near_tag);
                                            have separate(memory(*(&tmp1)), memory(sibling->rb_left)) by close();
                                            have separate(memory(*(&tmp1)), memory(sibling->rb_right)) by close();
                                            step(); // Read the new sibling's far child.
                                            have separate(statement(1).statement(1).statement(13).footprint, memory(sibling->rb_left)) by {
                                                close();
                                            }
                                            have sibling->rb_left == at(statement(1).statement(1).statement(13).entry, sibling->rb_left) by {
                                                preserve(memory(sibling->rb_left), statement(1).statement(1).statement(13));
                                            }
                                            have separate(statement(1).statement(1).statement(13).footprint, memory(sibling->rb_right)) by {
                                                close();
                                            }
                                            have sibling->rb_right == at(statement(1).statement(1).statement(13).entry, sibling->rb_right) by {
                                                preserve(memory(sibling->rb_right), statement(1).statement(1).statement(13));
                                            }
                                            if rb_root_black(zlm) == 1 {
                                                if rb_root_black(zrm) == 1 {
                                                    apply(ctx_erase_case2_right_red_exit(sid, id, zid, nt.model, zlm, zrm, Context::Right(sid, above, Color::Black, srm, um)));
                                                    unfold(red_deficit_tag);
                                                    fold(rb_red_parent_tag(parent, sid));
                                                    match zl.model ensuring {
                                                        owns rs: rb_at(tmp1);
                                                        fact rs.model == zlm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zlm == RbTree::Empty by { rewrite(zlm, zl.model); close(); }
                                                            unfold(zl);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have rs.model == zlm by { rewrite(zlm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, crm, clm) => {
                                                            have zlm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(zlm, zl.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), zlm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                            let { right: cl, left: cr } = unfold(zl);
                                                            have (tmp1->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp1->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp1->rb_left == at(statement(1).statement(1).statement(14).entry, tmp1->rb_left) by close();
                                                            have tmp1->rb_right == at(statement(1).statement(1).statement(14).entry, tmp1->rb_right) by close();
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                            have rs.model == zlm by { rewrite(zlm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                        },
                                                    }
                                                    // Before initialization, frame all eight bytes of the C pointer slot.
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_left)) by close();
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_right)) by close();
                                                    step(); // Read the sibling's right child.
                                                    have separate(statement(1).statement(1).statement(14).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(14).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(14).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(14).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(14).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(14).statement(0));
                                                    }
                                                    match zr.model ensuring {
                                                        owns ls: rb_at(tmp2);
                                                        fact ls.model == zrm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zrm == RbTree::Empty by { rewrite(zrm, zr.model); close(); }
                                                            unfold(zr);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let ls = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                            have ls.model == zrm by { rewrite(zrm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, crm, clm) => {
                                                            have zrm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(zrm, zr.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), zrm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                            let { right: cl, left: cr } = unfold(zr);
                                                            have (tmp2->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp2->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp2->rb_left == at(statement(1).statement(1).statement(14).statement(1).entry, tmp2->rb_left) by close();
                                                            have tmp2->rb_right == at(statement(1).statement(1).statement(14).statement(1).entry, tmp2->rb_right) by close();
                                                            let ls = fold(rb_at(tmp2), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                            have ls.model == zrm by { rewrite(zrm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                        },
                                                    }
                                                    have separate(memory(sibling->__rb_parent_color), memory(sibling->rb_left)) by close();
                                                    have separate(memory(sibling->__rb_parent_color), memory(sibling->rb_right)) by close();
                                                    step(); // Recolor the sibling red, preserving its parent.
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(14).statement(1).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(14).statement(1).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(14).statement(1).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(14).statement(1).statement(0));
                                                    }
                                                    have zid->__rb_parent_color == address(id) by { rewrite(id, parent); close(); }
                                                    have (zid->__rb_parent_color & 1) == 0 by { rewrite(zid->__rb_parent_color, address(id)); deduce(aligned(id, 8)); }
                                                    have (zid->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                    have zid->__rb_parent_color == address(id) + (zid->__rb_parent_color & 1) by { rewrite((zid->__rb_parent_color & 1), 0); rewrite(zid->__rb_parent_color, address(id)); close(); }
                                                    let sn = fold(rb_at(sibling), { model: RbTree::Node(zid, id, Color::Red, zlm, zrm), right: ls, left: rs });
                                                    have rb_parent_is(nt.model, id) == 1 by { rewrite(id, parent); close(); }
                                                    have rb_parent_is(sn.model, id) == 1 by { rewrite(sn.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)); reveal(rb_parent_is(RbTree::Node(zid, id, Color::Red, zlm, zrm), id)); rewrite(rb_parent_is(RbTree::Node(zid, id, Color::Red, zlm, zrm), id), ((if id == id { 1 } else { 0 }) as int32)); close(); }
                                                    unfold(rb_red_parent_tag(parent, sid));
                                                    have parent->__rb_parent_color == address(sid) by { close(); }
                                                    have (parent->__rb_parent_color & 1) == 0 by { rewrite(parent->__rb_parent_color, address(sid)); deduce(aligned(sid, 8)); }
                                                    let red_flip = statement(1).statement(1).statement(14).statement(1).statement(1).entry;
                                                    have at(red_flip, parent->__rb_parent_color) == address(sid) by close();
                                                    have separate(memory(parent->__rb_parent_color), memory(parent->rb_left)) by close();
                                                    have separate(memory(parent->__rb_parent_color), memory(parent->rb_right)) by close();
                                                    step(); step(); // Select the red parent and blacken it.
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(1).statement(0).footprint, memory(parent->rb_left)) by {
                                                        close();
                                                    }
                                                    have parent->rb_left == at(red_flip, parent->rb_left) by {
                                                        preserve(memory(parent->rb_left), statement(1).statement(1).statement(14).statement(1).statement(1).statement(0));
                                                    }
                                                    have parent->rb_left == zid by { rewrite(parent->rb_left, at(red_flip, parent->rb_left)); close(); }
                                                    have separate(statement(1).statement(1).statement(14).statement(1).statement(1).statement(0).footprint, memory(parent->rb_right)) by {
                                                        close();
                                                    }
                                                    have parent->rb_right == at(red_flip, parent->rb_right) by {
                                                        preserve(memory(parent->rb_right), statement(1).statement(1).statement(14).statement(1).statement(1).statement(0));
                                                    }
                                                    have parent->rb_right == node by { rewrite(parent->rb_right, at(red_flip, parent->rb_right)); close(); }
                                                    // State the C word addition first, then its exact value.
                                                    have parent->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64) by {
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64); close();
                                                    }
                                                    have parent->__rb_parent_color == address(sid) + 1 by {
                                                        rewrite(parent->__rb_parent_color, integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(sid));
                                                        deduce(aligned(sid, 8));
                                                    }
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(sid) + 1); deduce(aligned(sid, 8)); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have ((address(sid) + 1) & ~3) == address(sid) by {
                                                        deduce(aligned(sid, 8));
                                                    }
                                                    have (parent->__rb_parent_color & ~3) == address(sid) by {
                                                        rewrite(parent->__rb_parent_color, address(sid) + 1); close();
                                                    }
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                    let nc = fold(ctx_at(node, root), { model: Context::Right(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), sibling: sn, up: red_up });
                                                    have plug(nc.model, nt.model) == plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model)) by { rewrite(nc.model, Context::Right(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um))); reveal(plug(Context::Right(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model)); rewrite(plug(Context::Right(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model), plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(id, sid, Color::Black(), RbTree::Node(zid, id, Color::Red(), zlm, zrm), nt.model))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(nc.model, nt.model)));
                                                        rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32));
                                                        rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))); close();
                                                    }
                                                    have plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model)) == plug(um, RbTree::Node(sid, above, Color::Black, srm, RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))) by { reveal(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))); rewrite(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model)), plug(um, RbTree::Node(sid, above, Color::Black(), srm, RbTree::Node(id, sid, Color::Black(), RbTree::Node(zid, id, Color::Red(), zlm, zrm), nt.model)))); close(); }
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(sid, above, Color::Black, srm, RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))) by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))); close(); }
                                                    apply(erase_flips_red_all_right_red_result(id, above, sid, zid, srm, zlm, zrm, um, nt.model));
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, Color::Black, srm, RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model)))); rewrite(plug(um, RbTree::Node(sid, above, Color::Black, srm, RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))), erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model)); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))); rewrite(rb_inorder(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), nt.model))), rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model))); rewrite(rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model))); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                    step(); // The red-parent color flip completes the repair.

                                                } else {

                                                    match zl.model ensuring {
                                                        owns rs: rb_at(tmp1);
                                                        fact rs.model == zlm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zlm == RbTree::Empty by { rewrite(zlm, zl.model); close(); }
                                                            unfold(zl);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have rs.model == zlm by { rewrite(zlm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, crm, clm) => {
                                                            have zlm == RbTree::Node(cid, cp, cc, crm, clm) by { rewrite(zlm, zl.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, crm, clm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, crm, clm), zlm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, crm, clm));
                                                            let { right: cl, left: cr } = unfold(zl);
                                                            have (tmp1->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp1->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp1->rb_left == at(statement(1).statement(1).statement(14).entry, tmp1->rb_left) by close();
                                                            have tmp1->rb_right == at(statement(1).statement(1).statement(14).entry, tmp1->rb_right) by close();
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, crm, clm), right: cl, left: cr });
                                                            have rs.model == zlm by { rewrite(zlm, RbTree::Node(cid, cp, cc, crm, clm)); close(); }
                                                        },
                                                    }
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_left)) by close();
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_right)) by close();
                                                    step(); // Read the sibling's right child.
                                                    have separate(statement(1).statement(1).statement(14).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(14).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(14).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(14).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(14).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(14).statement(0));
                                                    }
                                                    match zr.model {
                                                        RbTree::Empty => {
                                                            have zrm == RbTree::Empty by { rewrite(zrm, zr.model); close(); }
                                                            have rb_root_black(zrm) == 1 by { rewrite(zrm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                            close();
                                                        },
                                                        RbTree::Node(iid, ip, ic, ilm, irm) => {
                                                            have zrm == RbTree::Node(iid, ip, ic, ilm, irm) by { rewrite(zrm, zr.model); close(); }
                                                            have not(rb_root_black(RbTree::Node(iid, ip, ic, ilm, irm)) == 1) by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), zrm); close(); }
                                                            apply(outer_nonblack_node_color(iid, ip, ic, ilm, irm));
                                                            have rb_parent_is(RbTree::Node(iid, ip, ic, ilm, irm), zid) == 1 by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), zrm); rewrite(zid, parent->rb_left); close(); }
                                                            apply(rb_parent_is_node_parent(iid, ip, ic, ilm, irm, zid));
                                                            have zrm == RbTree::Node(iid, zid, Color::Red, ilm, irm) by { rewrite(zrm, RbTree::Node(iid, ip, ic, ilm, irm)); rewrite(ip, zid); rewrite(ic, Color::Red); close(); }
                                                            have ctx_rb(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm)), Context::Right(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm); close(); }
                                                            have rb_parent_consistent(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm)), Context::Right(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm); close(); }
                                                            apply(ctx_erase_case3_right_exit(sid, id, Color::Red, zid, iid, nt.model, zlm, ilm, irm, Context::Right(sid, above, Color::Black, srm, um)));

                                                            apply(ctx_rb_right_sibling(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm)), Context::Right(sid, above, Color::Black, srm, um), Nat::Succ(black_height(nt.model)), Color::Black));
                                                            apply(is_rb_node_right(zid, id, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm)));
                                                            apply(is_rb_red_node_children_are_black(iid, zid, ilm, irm));
                                                            let { left: il, right: ir } = unfold(zr);
                                                            have tmp2 == iid;
                                                            have sibling == zid;
                                                            have (iid->__rb_parent_color & 1) == 0 by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                            unfold(red_deficit_tag);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close(); }
                                                            have iid->rb_right == tmp2->rb_right by {
                                                                rewrite(iid, tmp2); close();
                                                            }
                                                            have iid->rb_left == tmp2->rb_left by { rewrite(iid, tmp2); close(); }
                                                            let inner_inputs = region(128).entry;
                                                            let kept_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                            let kept_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                                            let kept_sibling_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, zid->rb_left)) });
                                                            let kept_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_right)) });
                                                            step(); // The red near child selects case 3.
                                                            step(); // Leave the untaken case-2 body.
                                                            step(); // Read its left child.
                                                            have tmp1 == at(inner_inputs, tmp2->rb_left) by close();
                                                            have tmp1 == at(inner_inputs, iid->rb_left) by {
                                                                rewrite(at(inner_inputs, iid->rb_left), at(inner_inputs, tmp2->rb_left)); close();
                                                            }
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Move that child under the old sibling.
                                                            have sibling->rb_right == tmp1 by deduce();
                                                            let kept_updated_sibling_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(tmp1) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Put the old sibling under the red node.
                                                            have tmp2->rb_left == sibling by deduce();
                                                            let kept_updated_near_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(zid) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Update the parent's child link.
                                                            unfold(kept_updated_near_link);
                                                            unfold(kept_updated_sibling_right);
                                                            unfold(kept_parent_tag);
                                                            unfold(kept_parent_right);
                                                            unfold(kept_sibling_left);
                                                            unfold(kept_near_right);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                            }
                                                            have aligned(zid, 8);
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                            have parent->rb_right == node;
                                                            have parent->rb_left == iid;
                                                            have iid->rb_left == zid;
                                                            have zid->rb_right == tmp1;
                                                            have zid->rb_left == at(inner_inputs, zid->rb_left);
                                                            have iid->rb_right == at(inner_inputs, iid->rb_right);
                                                            let first_update = region(233).exit;
                                                            match il.model ensuring {
                                                                owns first_near: rb_at(tmp1);
                                                                owns parent->rb_left;
                                                                owns parent->rb_right;
                                                                owns iid->rb_left;
                                                                owns iid->rb_right;
                                                                owns zid->rb_left;
                                                                owns zid->rb_right;
                                                                fact first_near.model == rb_reparent(ilm, zid);
                                                                fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                                fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid;
                                                                fact parent->rb_right == node;
                                                                fact parent->rb_left == iid;
                                                                fact iid->rb_left == zid;
                                                                fact zid->rb_right == tmp1;
                                                                fact zid->rb_left == at(inner_inputs, zid->rb_left);
                                                                fact iid->rb_right == at(inner_inputs, iid->rb_right);
                                                            } {
                                                                RbTree::Empty => {
                                                                    have ilm == RbTree::Empty by { rewrite(ilm, il.model); close(); }
                                                                    unfold(il);
                                                                    step(); step(); // Select and leave the null grandchild branch.
                                                                    let first_near = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                                    have first_near.model == rb_reparent(ilm, zid) by { rewrite(ilm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, zid)); rewrite(rb_reparent(RbTree::Empty, zid), RbTree::Empty()); close(); }
                                                                },
                                                                RbTree::Node(cid, cp, cc, clm, crm) => {
                                                                    have ilm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(ilm, il.model); close(); }
                                                                    have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), ilm); close(); }
                                                                    apply(outer_black_node_color(cid, cp, cc, clm, crm));
                                                                    let { left: cl, right: cr } = unfold(il);
                                                                    have tmp1 == cid;
                                                                    step(); // Enter the nonempty grandchild update.
                                                                    have separate(memory(parent->__rb_parent_color), memory(tmp1->__rb_parent_color));
                                                                    let parent_links_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(parent->rb_left) });
                                                                    let parent_links_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(parent->rb_right) });
                                                                    let inner_links_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(iid->rb_left) });
                                                                    let inner_links_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(iid->rb_right) });
                                                                    let sibling_links_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(zid->rb_left) });
                                                                    let sibling_links_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(zid->rb_right) });
                                                                    let unchanged_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                                    step(); // Store its new black parent word.
                                                                    unfold(unchanged_parent_tag);
                                                                    unfold(parent_links_left);
                                                                    unfold(parent_links_right);
                                                                    unfold(inner_links_left);
                                                                    unfold(inner_links_right);
                                                                    unfold(sibling_links_left);
                                                                    unfold(sibling_links_right);
                                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();

                                                                    have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                                    have cid->__rb_parent_color == (address(zid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == cid, sibling == zid); }
                                                                    have cid->__rb_parent_color == address(zid) + 1 by { apply(aligned_or_black_tag(zid)); rewrite(cid->__rb_parent_color, (address(zid) | 1)); close(); }
                                                                    have (cid->__rb_parent_color & 1) == 1 by {
                                                                        have (address(zid) & 7u64) == 0u64 by { close(); }
                                                                        apply(click::integer::uint64_mask_subset(address(zid), 7u64, 1u64));
                                                                        rewrite(cid->__rb_parent_color, (address(zid) | 1));
                                                                        apply(sets_low_parent_bit(address(zid)));
                                                                    }
                                                                    have cid->__rb_parent_color == address(zid) + (cid->__rb_parent_color & 1) by { close(); }
                                                                    have (cid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                                    let first_near = fold(rb_at(tmp1), { model: RbTree::Node(cid, zid, Color::Black, clm, crm), left: cl, right: cr });
                                                                    have first_near.model == rb_reparent(ilm, zid) by { rewrite(ilm, RbTree::Node(cid, cp, cc, clm, crm)); rewrite(cc, Color::Black); reveal(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), zid)); rewrite(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), zid), RbTree::Node(cid, zid, Color::Black(), clm, crm)); close(); }
                                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                                    have parent->rb_right == node by { close(); }
                                                                    have parent->rb_left == iid by { close(); }
                                                                    have iid->rb_left == zid by { close(); }
                                                                    have zid->rb_right == tmp1 by { close(); }
                                                                    have zid->rb_left == at(inner_inputs, zid->rb_left) by { close(); }
                                                                    have iid->rb_right == at(inner_inputs, iid->rb_right) by { close(); }
                                                                },
                                                            }
                                                            let outer_sibling_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, zid->rb_left)) });
                                                            let callback_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                            let callback_sibling_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(tmp1) });
                                                            let callback_new_sibling_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(zid) });
                                                            let callback_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_right)) });
                                                            step(); // The augmentation callback preserves tree fields.
                                                            step(); step(); // Select the new sibling and far child for case 4.
                                                            have tmp1 == zid;
                                                            have sibling == iid;
                                                            have parent->rb_right == node by close();
                                                            have iid->rb_left == zid by close();
                                                            unfold(callback_near_right);
                                                            unfold(callback_new_sibling_link);
                                                            have zid->rb_left == at(inner_inputs, zid->rb_left) by close();
                                                            let outer_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });

                                                            let outer_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(zid) });
                                                            step(); // Read the near child.
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                            let outer_updated_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(tmp2) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                            have sibling->rb_right == parent by deduce();
                                                            let outer_updated_sibling_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(parent) });
                                                            step(); // Blacken the far child.
                                                            unfold(outer_updated_sibling_link);
                                                            unfold(outer_updated_parent_left);
                                                            unfold(outer_parent_right);
                                                            unfold(outer_near_left);
                                                            unfold(callback_parent_tag);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                            }
                                                            have zid->__rb_parent_color == (address(sibling) | 1) by close();
                                                            have zid->__rb_parent_color == (address(iid) | 1) by { deduce(zid->__rb_parent_color == (address(sibling) | 1), tmp1 == zid, sibling == iid); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                                rewrite(at(inner_inputs, parent->__rb_parent_color), address(sid) + color_bit(Color::Red));
                                                                close();
                                                            }
                                                            have parent->rb_right == node by close();
                                                            have parent->rb_left == tmp2 by close();
                                                            have iid->rb_right == parent by close();
                                                            have iid->rb_right == parent by { close(); }
                                                            have iid->rb_left == tmp1;
                                                            have iid->rb_left == zid by { close(); }
                                                            have id->rb_right == node by { deduce(parent->rb_right == node, parent == id); }
                                                            have aligned(iid, 8) by close();
                                                            have zid->__rb_parent_color == address(iid) + 1 by {
                                                                apply(aligned_or_black_tag(iid)); rewrite(zid->__rb_parent_color, (address(iid) | 1)); close();
                                                            }
                                                            have (zid->__rb_parent_color & 1) == 1 by {
                                                                have (address(iid) & 7u64) == 0u64 by { close(); }
                                                                apply(click::integer::uint64_mask_subset(address(iid), 7u64, 1u64));
                                                                rewrite(zid->__rb_parent_color, (address(iid) | 1));
                                                                apply(sets_low_parent_bit(address(iid)));
                                                            }
                                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by {
                                                                reveal(color_bit(Color::Black));
                                                                rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                            }
                                                            have zid->__rb_parent_color == address(iid) + (zid->__rb_parent_color & 1) by {
                                                                rewrite((zid->__rb_parent_color & 1), 1); close();
                                                            }
                                                            have ((zid->__rb_parent_color & ~3) as (struct rb_node *)) == sibling by close();
                                                            let kept_far_tag = fold(rb_context_tag(zid, iid), { color: Color::Black });
                                                            match ir.model ensuring {
                                                                owns near: rb_at(tmp2);
                                                                owns iid->rb_left;
                                                                owns iid->rb_right;
                                                                fact near.model == rb_reparent(irm, parent);
                                                                fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                                fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid;
                                                                fact parent->rb_right == node;
                                                                fact parent->rb_left == tmp2;
                                                                fact iid->rb_right == parent;
                                                                fact iid->rb_left == zid;
                                                            } {
                                                                RbTree::Empty => {
                                                                    have irm == RbTree::Empty by { rewrite(irm, ir.model); close(); }
                                                                    unfold(ir);
                                                                    have tmp2 == 0;
                                                                    step(); step(); // Select and complete the empty C arm.
                                                                    let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                                    have near.model == rb_reparent(irm, parent) by { rewrite(irm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                                },
                                                                RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                                    have irm == RbTree::Node(nid, np, nc, nlm, nrm) by { rewrite(irm, ir.model); close(); }
                                                                    let { left: nl, right: nr } = unfold(ir);
                                                                    have tmp2 == nid;
                                                                    have tmp2 != 0;
                                                                    have separate(memory(iid->rb_right), memory(tmp2->__rb_parent_color));
                                                                    have separate(memory(iid->rb_right), memory(tmp2->__rb_parent_color)) by close();
                                                                    have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                                    step(); // Select the nonempty near-child parent update.
                                                                    have separate(memory(parent->__rb_parent_color), memory(tmp2->__rb_parent_color));
                                                                    let near_call_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(iid->rb_left) });
                                                                    let near_call_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(parent) });
                                                                    let unchanged_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                                    step(rb_set_parent);
                                                                    unfold(unchanged_parent_tag);
                                                                    unfold(near_call_left);
                                                                    unfold(near_call_right);
                                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();

                                                                    have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                        deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                                    }
                                                                    have tmp2->__rb_parent_color == (color_bit(nc) | address(parent)) by { rewrite(tmp2->__rb_parent_color, ((at(statement(1).statement(1).statement(19).entry, tmp2->__rb_parent_color) & 1) | address(parent))); rewrite((at(statement(1).statement(1).statement(19).entry, tmp2->__rb_parent_color) & 1), color_bit(nc)); close(); }
                                                                    apply(aligned_parent_color_word(parent, nc));
                                                                    have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                        rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent))); close();
                                                                    }
                                                                    have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                        rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                        if color_bit(nc) == 0 { rewrite(color_bit(nc), 0); have aligned(parent, 2) by deduce(aligned(parent, 8)); close(); } else { apply(color_bit_nonzero_is_one(nc)); rewrite(color_bit(nc), 1); deduce(aligned(parent, 8)); }
                                                                    }
                                                                    have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1) by { rewrite((tmp2->__rb_parent_color & 1), color_bit(nc)); close(); }
                                                                    let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), left: nl, right: nr });
                                                                    have near.model == rb_reparent(irm, parent) by { rewrite(irm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                                    have id->rb_right == node;
                                                                    have parent->rb_right == node;
                                                                    have parent->rb_left == tmp2 by { close(); }
                                                                    have iid->rb_right == parent by close();
                                                                    have iid->rb_left == tmp1;
                                                                    have iid->rb_left == zid by { close(); }
                                                                },
                                                            }
                                                            unfold(kept_far_tag);
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(parent->__rb_parent_color, at(inner_inputs, parent->__rb_parent_color)); close(); }
                                                            have red_up.model == Context::Right(sid, above, Color::Black, srm, um) by close();
                                                            apply(ctx_parent_word_from_color(red_up.model, sid, parent->__rb_parent_color, Color::Red));
                                                            have parent->rb_right == node by close();
                                                            have parent->rb_left == tmp2 by close();
                                                            have iid->rb_right == parent by close();
                                                            have iid->rb_left == zid by close();
                                                            have zid->__rb_parent_color == address(iid) + 1 by close();
                                                            have (zid->__rb_parent_color & 1) == 1 by close();
                                                            have zid->__rb_parent_color == address(iid) + (zid->__rb_parent_color & 1) by close();
                                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by close();
                                                            have ((zid->__rb_parent_color & ~3) as (struct rb_node *)) == sibling by close();
                                                            apply(rb_reparent_parent_is(ilm, zid));
                                                            unfold(callback_sibling_right);
                                                            unfold(outer_sibling_left);
                                                            have zid->rb_right == at(first_update, tmp1) by close();
                                                            have zid->rb_left == at(inner_inputs, zid->rb_left) by close();
                                                            let far_tree = fold(rb_at(zid), { model: RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), left: rs, right: first_near });
                                                            apply(rb_parent_is_node_of(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)));
                                                            fold(rb_child_links(iid, zid, parent));
                                                            fold(rb_child_links(parent, tmp2, node));
                                                            let outer_rotation = statement(1).statement(1).statement(20).entry;
                                                            apply(ctx_node_is_identity(red_up.model, sid));
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            let { after: red_up } = step(__rb_rotate_set_parents, { c: red_up });
                                                            step(); // The augmentation callback preserves the tree resources.
                                                            unfold(rb_child_links(iid, zid, parent));
                                                            unfold(rb_child_links(parent, tmp2, node));
                                                            have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color);
                                                            have iid->__rb_parent_color == iid->__rb_parent_color by { close(); }
                                                            have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color) by close();
                                                            have iid->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(iid->__rb_parent_color, at(outer_rotation, parent->__rb_parent_color)); close(); }
                                                            have (iid->__rb_parent_color & 1) == color_bit(Color::Red) by {
                                                                rewrite(iid->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                                apply(aligned_parent_color_bit(sid, Color::Red)); close();
                                                            }
                                                            have iid->__rb_parent_color == address(sid) + (iid->__rb_parent_color & 1) by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); close(); }
                                                            have parent->__rb_parent_color == address(iid) + 1;
                                                            have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(iid) + 1); deduce(aligned(iid, 8)); }
                                                            have parent->__rb_parent_color == address(iid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                            have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                            have iid->rb_right == parent by close();
                                                            have iid->rb_left == zid by close();
                                                            let rotated_up = fold(ctx_at(parent, root), { model: Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), sibling: far_tree, up: red_up });
                                                            have ctx_node_is(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), iid) == 1 by { reveal(ctx_node_is(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), iid)); rewrite(ctx_node_is(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), iid), ((if iid == iid { 1 } else { 0 }) as int32)); close(); }
                                                            apply(ctx_reroot_fixed(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), iid));
                                                            have near.model == rb_reparent(irm, id) by { rewrite(id, parent); close(); }
                                                            apply(rb_reparent_parent_is(irm, id));
                                                            have parent->rb_right == node by close();
                                                            have parent->rb_left == tmp2 by close();
                                                            let nc = fold(ctx_at(node, root), { model: Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um))), sibling: near, up: rotated_up });
                                                            have plug(nc.model, nt.model) == plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))) by { rewrite(nc.model, Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)))); reveal(plug(Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um))), nt.model)); rewrite(plug(Context::Right(id, iid, Color::Black, rb_reparent(irm, id), Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um))), nt.model), plug(Context::Right(iid, sid, Color::Red(), RbTree::Node(zid, iid, Color::Black(), zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black(), srm, um)), RbTree::Node(id, iid, Color::Black(), rb_reparent(irm, id), nt.model))); reveal(plug(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))); rewrite(plug(Context::Right(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), Context::Right(sid, above, Color::Black, srm, um)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)), plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(zid, iid, Color::Black(), zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black(), rb_reparent(irm, id), nt.model)))); close(); }
                                                            have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); close(); }
                                                            have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))); close(); }
                                                            have plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))) == erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm))), um), nt.model) by {
                                                                apply(erase_flips_red_all_right_inner_red_result(id, above, sid, zid, iid, srm, zlm, ilm, irm, um, nt.model));
                                                            }
                                                            have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                                rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))));
                                                                rewrite(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))), erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm))), um), nt.model));
                                                                rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm);
                                                                rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close();
                                                            }
                                                            have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                                rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model))));
                                                                rewrite(rb_inorder(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, zlm, rb_reparent(ilm, zid)), RbTree::Node(id, iid, Color::Black, rb_reparent(irm, id), nt.model)))), rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(iid, zid, Color::Red, ilm, irm)), Context::Right(sid, above, Color::Black, srm, um)), nt.model)));
                                                                rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm);
                                                                rewrite(rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model)));
                                                                rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close();
                                                            }
                                                            step(); // Break after both rotations with a balanced whole tree.
                                                        },
                                                    }

                                                }
                                            } else {
                                                unfold(red_deficit_tag);
                                                match zl.model {
                                                    RbTree::Empty => {
                                                        have zlm == RbTree::Empty by { rewrite(zlm, zl.model); close(); }
                                                        have rb_root_black(zlm) == 1 by { rewrite(zlm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                        close();
                                                    },
                                                    RbTree::Node(rid, rp, rc, rlm, rrm) => {
                                                        have zlm == RbTree::Node(rid, rp, rc, rlm, rrm) by { rewrite(zlm, zl.model); close(); }
                                                        have not(rb_root_black(RbTree::Node(rid, rp, rc, rlm, rrm)) == 1) by { rewrite(RbTree::Node(rid, rp, rc, rlm, rrm), zlm); close(); }
                                                        apply(outer_nonblack_node_color(rid, rp, rc, rlm, rrm));
                                                        have rb_parent_is(RbTree::Node(rid, rp, rc, rlm, rrm), zid) == 1 by { rewrite(RbTree::Node(rid, rp, rc, rlm, rrm), zlm); close(); }
                                                        apply(rb_parent_is_node_parent(rid, rp, rc, rlm, rrm, zid));
                                                        have zlm == RbTree::Node(rid, zid, Color::Red, rlm, rrm) by { rewrite(zlm, RbTree::Node(rid, rp, rc, rlm, rrm)); rewrite(rp, zid); rewrite(rc, Color::Red); close(); }
                                                        have ctx_rb(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm), Context::Right(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zlm); close(); }
                                                        have rb_parent_consistent(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zlm); close(); }
                                                        apply(ctx_erase_case4_right_exit(sid, id, Color::Red, zid, rid, nt.model, zrm, rlm, rrm, Context::Right(sid, above, Color::Black, srm, um)));
                                                        let direct_inputs = statement(1).statement(1).statement(14).entry;
                                                        let { left: rl, right: rr } = unfold(zl);
                                                        have tmp1 == rid;
                                                        have sibling == zid;
                                                        have (rid->__rb_parent_color & 1) == 0 by { rewrite((rid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                        have parent->__rb_parent_color == address(sid) + color_bit(Color::Red);
                                                        have parent->rb_right == node;
                                                        have sibling->rb_left == tmp1;
                                                        have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                        have rid->rb_left == tmp1->rb_left by { rewrite(rid, tmp1); close(); }
                                                        have rid->rb_right == tmp1->rb_right by { rewrite(rid, tmp1); close(); }
                                                        let direct_far_left = fold(rb_saved_link(&rid->rb_left), { model: RbSavedLink::Link(rid->rb_left) });
                                                        let direct_far_right = fold(rb_saved_link(&rid->rb_right), { model: RbSavedLink::Link(rid->rb_right) });
                                                        let direct_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                        let direct_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(node) });
                                                        let direct_sibling_left = fold(rb_saved_link(&at(direct_inputs, sibling)->rb_left), { model: RbSavedLink::Link(rid) });
                                                        step(); // Select the red far-child branch.
                                                        step(); // Leave the untaken cases-2/3 body.
                                                        step(); // Read the near child.
                                                        step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                        let direct_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(tmp2) });
                                                        step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                        have sibling->rb_right == parent by deduce();
                                                        have at(direct_inputs, sibling) == sibling by close();
                                                        have at(direct_inputs, sibling)->rb_right == parent by { rewrite(at(direct_inputs, sibling), sibling); close(); }
                                                        let direct_sibling_right = fold(rb_saved_link(&at(direct_inputs, sibling)->rb_right), { model: RbSavedLink::Link(parent) });
                                                        step(); // Reparent and blacken the far child.
                                                        have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                        have rid->__rb_parent_color == (address(zid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == rid, sibling == zid); }
                                                        have aligned(zid, 8) by close();
                                                        apply(aligned_parent_word_from_bit(zid, 1));
                                                        have rid->__rb_parent_color == address(zid) + 1 by {
                                                            rewrite(rid->__rb_parent_color, (address(zid) | 1)); close();
                                                        }
                                                        have (rid->__rb_parent_color & 1) == 1 by {
                                                            have (address(zid) & 7u64) == 0u64 by { close(); }
                                                            apply(click::integer::uint64_mask_subset(address(zid), 7u64, 1u64));
                                                            rewrite(rid->__rb_parent_color, (address(zid) | 1));
                                                            apply(sets_low_parent_bit(address(zid)));
                                                        }
                                                        have (rid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                        have rid->__rb_parent_color == address(zid) + (rid->__rb_parent_color & 1) by close();
                                                        have ((rid->__rb_parent_color & ~3) as (struct rb_node *)) == zid by close();
                                                        unfold(direct_far_left);
                                                        unfold(direct_far_right);
                                                        let far_tree = fold(rb_at(rid), { model: RbTree::Node(rid, zid, Color::Black, rlm, rrm), left: rl, right: rr });
                                                        match zr.model ensuring {
                                                            owns near: rb_at(tmp2);
                                                            fact near.model == rb_reparent(zrm, parent);
                                                        } {
                                                            RbTree::Empty => {
                                                                have zrm == RbTree::Empty;
                                                                unfold(zr);
                                                                have tmp2 == 0;
                                                                step(); step(); // Select and complete the empty C arm.
                                                                let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                                have near.model == rb_reparent(zrm, parent) by { rewrite(zrm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                            },
                                                            RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                                have zrm == RbTree::Node(nid, np, nc, nlm, nrm);
                                                                let { left: nl, right: nr } = unfold(zr);
                                                                have tmp2 == nid;
                                                                have tmp2 != 0;
                                                                have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                                step(); // Select the nonempty near-child parent update.
                                                                step(rb_set_parent);
                                                                have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                    deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                                }
                                                                have tmp2->__rb_parent_color == (color_bit(nc) | address(parent));
                                                                have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                    rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent)));
                                                                    apply(aligned_parent_color_word(parent, nc)); close();
                                                                }
                                                                have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                    rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                    apply(aligned_parent_color_bit(parent, nc)); close();
                                                                }
                                                                have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1);
                                                                let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), left: nl, right: nr });
                                                                have near.model == rb_reparent(zrm, parent) by { rewrite(zrm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                            },
                                                        }
                                                        unfold(direct_parent_tag);
                                                        unfold(direct_parent_right);
                                                        unfold(direct_parent_left);
                                                        unfold(direct_sibling_left);
                                                        unfold(direct_sibling_right);
                                                        have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                            rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                            rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                        }
                                                        have red_up.model == Context::Right(sid, above, Color::Black, srm, um) by close();
                                                        apply(ctx_parent_word_from_color(red_up.model, sid, parent->__rb_parent_color, Color::Red));
                                                        apply(rb_parent_is_node_of(rid, zid, Color::Black, rlm, rrm));
                                                        fold(rb_child_links(zid, rid, parent));
                                                        fold(rb_child_links(parent, tmp2, node));
                                                        apply(ctx_node_is_identity(red_up.model, sid));
                                                        let { after: red_up } = step(__rb_rotate_set_parents, { c: red_up });
                                                        step(); // The augmentation callback preserves the tree resources.
                                                        unfold(rb_child_links(zid, rid, parent));
                                                        unfold(rb_child_links(parent, tmp2, node));
                                                        have sibling->__rb_parent_color == at(statement(1).statement(1).statement(20).entry, parent->__rb_parent_color);
                                                        have at(direct_inputs, sibling)->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                        have at(direct_inputs, sibling)->__rb_parent_color == at(statement(1).statement(1).statement(20).entry, parent->__rb_parent_color);
                                                        have at(direct_inputs, sibling)->__rb_parent_color == address(sid) + color_bit(Color::Red);
                                                        have (at(direct_inputs, sibling)->__rb_parent_color & 1) == color_bit(Color::Red) by {
                                                            rewrite(at(direct_inputs, sibling)->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                            apply(aligned_parent_color_bit(sid, Color::Red)); close();
                                                        }
                                                        have at(direct_inputs, sibling)->__rb_parent_color == address(sid) + (at(direct_inputs, sibling)->__rb_parent_color & 1);
                                                        have parent->__rb_parent_color == address(zid) + 1;
                                                        have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(zid) + 1); deduce(aligned(zid, 8)); }
                                                        have parent->__rb_parent_color == address(zid) + (parent->__rb_parent_color & 1);
                                                        have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                        have at(direct_inputs, sibling)->rb_right == parent by close();
                                                        have at(direct_inputs, sibling)->rb_left == rid by close();
                                                        let rotated_up = fold(ctx_at(parent, root), { model: Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), sibling: far_tree, up: red_up });
                                                        have ctx_node_is(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), zid) == 1 by { reveal(ctx_node_is(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), zid)); rewrite(ctx_node_is(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), zid), ((if zid == zid { 1 } else { 0 }) as int32)); close(); }
                                                        apply(ctx_reroot_fixed(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), zid));
                                                        have near.model == rb_reparent(zrm, id) by { rewrite(id, parent); close(); }
                                                        apply(rb_reparent_parent_is(zrm, id));
                                                        have parent->rb_right == node by { close(); }
                                                        have parent->rb_left == tmp2 by { close(); }
                                                        let nc = fold(ctx_at(node, root), { model: Context::Right(id, zid, Color::Black, rb_reparent(zrm, id), Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um))), sibling: near, up: rotated_up });
                                                        have plug(nc.model, nt.model) == plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model))) by { rewrite(nc.model, Context::Right(id, zid, Color::Black, rb_reparent(zrm, id), Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)))); reveal(plug(Context::Right(id, zid, Color::Black, rb_reparent(zrm, id), Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um))), nt.model)); rewrite(plug(Context::Right(id, zid, Color::Black, rb_reparent(zrm, id), Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um))), nt.model), plug(Context::Right(zid, sid, Color::Red(), RbTree::Node(rid, zid, Color::Black(), rlm, rrm), Context::Right(sid, above, Color::Black(), srm, um)), RbTree::Node(id, zid, Color::Black(), rb_reparent(zrm, id), nt.model))); reveal(plug(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model))); rewrite(plug(Context::Right(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Right(sid, above, Color::Black, srm, um)), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)), plug(Context::Right(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(rid, zid, Color::Black(), rlm, rrm), RbTree::Node(id, zid, Color::Black(), rb_reparent(zrm, id), nt.model)))); close(); }
                                                        have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)))); close(); }
                                                        have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)))); close(); }
                                                        have rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm)) == 0 by { reveal(rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm))); rewrite(rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm)), (0 as int32)); close(); }
                                                        have erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm)), um), nt.model) == plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model))) by {
                                                            apply(erase_flips_red_all_right_outer_red_result(id, above, sid, zid, rid, srm, zrm, rlm, rrm, um, nt.model));
                                                        }
                                                        have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)))); rewrite(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model))), erase_flips_red_all_result(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm)), um), nt.model)); rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zlm); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                        have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)))); rewrite(rb_inorder(plug(Context::Right(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), RbTree::Node(id, zid, Color::Black, rb_reparent(zrm, id), nt.model)))), rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model))); rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zlm); rewrite(rb_inorder(plug(Context::Right(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Right(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Right(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, srm, RbTree::Node(zid, sid, Color::Black, zlm, zrm)), um), nt.model))); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                        step(); // Break with a balanced context around the unchanged focus.

                                                    },
                                                }
                                            }
                                        },
                                    }
                                },
                            }
                        },
                    }
                },
                Context::Left(id, above, pc, sm, um) => {
                    have ctx_node_is(Context::Left(id, above, pc, sm, um), parent) == 1 by {
                        rewrite(Context::Left(id, above, pc, sm, um), c.model); close();
                    }
                    have parent == id by {
                        apply(ctx_node_is_left_identity(id, above, pc, sm, um, parent));
                        close();
                    }
                    match sm {
                        RbTree::Empty => {
                            have erase_flips_red_all(c.model) == 0 by {
                                rewrite(c.model, Context::Left(id, above, pc, sm, um)); rewrite(sm, RbTree::Empty);
                                reveal(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Empty, um)));
                                rewrite(erase_flips_red_all(Context::Left(id, above, pc, RbTree::Empty, um)), (0 as int32)); close();
                            }
                            have not(erase_flips_red_all(c.model) == 1) by { rewrite(erase_flips_red_all(c.model), 0); close(); }
                            close();
                        },
                        RbTree::Node(sid, sp, sc, slm, srm) => {
                            match sc {
                                Color::Black => {


                                    have at(iteration, c.model) == c.model by close();
                                    have at(iteration, c.model) == Context::Left(id, above, pc, sm, um) by { rewrite(at(iteration, c.model), c.model); close(); }
                                    let { sibling: s, up: u } = unfold(c);
                                    let saved_parent_tag = fold(rb_context_tag(id, above), { color: pc });
                                    have aligned(id, 8) by { rewrite(id, parent); close(); }
                                    have rb_parent_is(RbTree::Node(sid, sp, sc, slm, srm), id) == 1 by {
                                        rewrite(RbTree::Node(sid, sp, sc, slm, srm), sm); rewrite(id, parent); close();
                                    }
                                    apply(rb_parent_is_node_parent(sid, sp, sc, slm, srm, id));
                                    have s.model == RbTree::Node(sid, id, Color::Black, slm, srm) by {
                                        rewrite(s.model, sm); rewrite(sm, RbTree::Node(sid, sp, sc, slm, srm));
                                        rewrite(sp, id); rewrite(sc, Color::Black); close();
                                    }
                                    have sm == RbTree::Node(sid, id, Color::Black, slm, srm) by {
                                        rewrite(sm, RbTree::Node(sid, sp, sc, slm, srm)); rewrite(sp, id); rewrite(sc, Color::Black); close();
                                    }
                                    have at(iteration, c.model) == Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um) by {
                                        rewrite(at(iteration, c.model), Context::Left(id, above, pc, sm, um)); rewrite(sm, RbTree::Node(sid, id, Color::Black, slm, srm)); close();
                                    }
                                    let { left: sl, right: sr } = unfold(s);
                                    step(); // Read the right sibling.
                                    let focus_split = region(6).exit;
                                    match t.model ensuring {
                                        owns nt: rb_at(node);
                                        fact nt.model == at(focus_split, t.model);
                                    } {
                                        RbTree::Empty => {
                                            have at(focus_split, t.model) == t.model by close();
                                            have at(focus_split, t.model) == RbTree::Empty by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            unfold(t);
                                            step(); // The nonnull sibling differs from the null focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Empty });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Empty); rewrite(at(focus_split, t.model), RbTree::Empty); close(); }
                                        },
                                        RbTree::Node(tid, tp, tc, tlm, trm) => {
                                            have at(focus_split, t.model) == t.model by close();
                                            have at(focus_split, t.model) == RbTree::Node(tid, tp, tc, tlm, trm) by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            let { left: tl, right: tr } = unfold(t);
                                            step(); // Separate subtrees distinguish the sibling from the focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Node(tid, tp, tc, tlm, trm), left: tl, right: tr });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Node(tid, tp, tc, tlm, trm)); rewrite(at(focus_split, t.model), RbTree::Node(tid, tp, tc, tlm, trm)); close(); }
                                        },
                                    }
                                    have is_rb(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_root_black(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_parent_is(nt.model, parent) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have (sid->__rb_parent_color & 1) == 1 by {
                                        rewrite((sid->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                    }
                                    // Connect the C sibling to its modeled black node.
                                    have at(iteration, id->rb_right) == sid by close();
                                    have parent->rb_right == at(iteration, id->rb_right) by {
                                        rewrite(parent, id); close();
                                    }
                                    have sibling == parent->rb_right by close();
                                    have sibling == sid by close();
                                    have sibling->__rb_parent_color == sid->__rb_parent_color by {
                                        close();
                                    }
                                    have (sibling->__rb_parent_color & 1) == 1 by {
                                        close();
                                    }
                                    have (sibling->__rb_parent_color & 1) != 0 by close();
                                    step(); step(); // Skip the red-sibling rotation.
                                    step(); // Read the sibling's right child.
                                    if rb_root_black(srm) == 1 {
                                        if rb_root_black(slm) == 1 {


                                            match sr.model ensuring {
                                                owns rs: rb_at(tmp1);
                                                fact rs.model == srm;
                                            } {
                                                RbTree::Empty => {
                                                    have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                    unfold(sr);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, clm, crm) => {
                                                    have srm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(srm, sr.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), srm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                    let { left: cl, right: cr } = unfold(sr);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp1->rb_left == at(statement(1).statement(1).statement(2).entry, tmp1->rb_left) by close();
                                                    have tmp1->rb_right == at(statement(1).statement(1).statement(2).entry, tmp1->rb_right) by close();
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                },
                                            }
                                            step(); // Read the sibling's left child.
                                            match sl.model ensuring {
                                                owns ls: rb_at(tmp2);
                                                fact ls.model == slm;
                                            } {
                                                RbTree::Empty => {
                                                    have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                                    unfold(sl);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let ls = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                    have ls.model == slm by { rewrite(slm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, clm, crm) => {
                                                    have slm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(slm, sl.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), slm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                    let { left: cl, right: cr } = unfold(sl);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp2->rb_left == at(statement(1).statement(1).statement(2).statement(1).entry, tmp2->rb_left) by close();
                                                    have tmp2->rb_right == at(statement(1).statement(1).statement(2).statement(1).entry, tmp2->rb_right) by close();
                                                    let ls = fold(rb_at(tmp2), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                    have ls.model == slm by { rewrite(slm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                },
                                            }
                                            have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == 1 by {
                                                rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0) == 1 by {
                                                reveal(rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)));
                                                rewrite(rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model))); close();
                                            }
                                            have erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have rb_inorder(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                            }
                                            have id->rb_right == sid by close();
                                            have id->rb_left == node by close();
                                            step(); // Recolor the sibling red, preserving its parent.
                                            unfold(saved_parent_tag);
                                            have parent->__rb_parent_color == id->__rb_parent_color by { rewrite(parent, id); close(); }
                                            have (parent->__rb_parent_color & 1) == color_bit(pc) by {
                                                rewrite(parent->__rb_parent_color, id->__rb_parent_color); close();
                                            }
                                            have id->rb_right == sid by close();
                                            have id->rb_left == node by close();
                                            have sid->__rb_parent_color == address(id) by { rewrite(id, parent); close(); }
                                            have (sid->__rb_parent_color & 1) == 0 by { rewrite(sid->__rb_parent_color, address(id)); deduce(aligned(id, 8)); }
                                            have (sid->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            have sid->__rb_parent_color == address(id) + (sid->__rb_parent_color & 1) by { rewrite((sid->__rb_parent_color & 1), 0); rewrite(sid->__rb_parent_color, address(id)); close(); }
                                            let sn = fold(rb_at(sid), { model: RbTree::Node(sid, id, Color::Red, slm, srm), left: ls, right: rs });
                                            have rb_parent_is(nt.model, id) == 1 by { rewrite(id, parent); close(); }
                                            have rb_parent_is(sn.model, id) == 1 by { rewrite(sn.model, RbTree::Node(sid, id, Color::Red, slm, srm)); reveal(rb_parent_is(RbTree::Node(sid, id, Color::Red, slm, srm), id)); rewrite(rb_parent_is(RbTree::Node(sid, id, Color::Red, slm, srm), id), ((if id == id { 1 } else { 0 }) as int32)); close(); }
                                            match pc {
                                                Color::Red => {
                                                    have ctx_rb(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Color::Red, pc); close(); }
                                                    have rb_parent_consistent(plug(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0) == 1 by { rewrite(Color::Red, pc); close(); }
                                                    apply(ctx_erase_case2_left_red_exit(above, id, sid, nt.model, slm, srm, um));
                                                    have (parent->__rb_parent_color & 1) == 0 by {
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Red); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 0); close();
                                                    }
                                                    let red_flip = statement(1).statement(1).statement(2).statement(1).statement(1).entry;
                                                    have at(red_flip, parent->__rb_parent_color) == address(above) by close();
                                                    have parent->__rb_parent_color == id->__rb_parent_color by { rewrite(parent, id); close(); }
                                                    have (id->__rb_parent_color & 1) == 0 by {
                                                        rewrite(id->__rb_parent_color, parent->__rb_parent_color); close();
                                                    }
                                                    have separate(memory(id->__rb_parent_color), memory(id->rb_right)) by close();
                                                    have separate(memory(id->__rb_parent_color), memory(id->rb_left)) by close();
                                                    step(); step(); // Select the red parent and blacken it.
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(1).statement(0).footprint, memory(id->rb_right)) by {
                                                        close();
                                                    }
                                                    have id->rb_right == at(red_flip, id->rb_right) by {
                                                        preserve(memory(id->rb_right), statement(1).statement(1).statement(2).statement(1).statement(1).statement(0));
                                                    }
                                                    have id->rb_right == sid by { rewrite(id->rb_right, at(red_flip, id->rb_right)); close(); }
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(1).statement(0).footprint, memory(id->rb_left)) by {
                                                        close();
                                                    }
                                                    have id->rb_left == at(red_flip, id->rb_left) by {
                                                        preserve(memory(id->rb_left), statement(1).statement(1).statement(2).statement(1).statement(1).statement(0));
                                                    }
                                                    have id->rb_left == node by { rewrite(id->rb_left, at(red_flip, id->rb_left)); close(); }
                                                    // State the C word addition first, then its exact value.
                                                    have id->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64) by {
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, id->__rb_parent_color), 1u64), ((at(red_flip, id->__rb_parent_color) as uint64) + 1u64) as uint64); close();
                                                    }
                                                    have parent->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64) by {
                                                        rewrite(parent->__rb_parent_color, id->__rb_parent_color);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), at(red_flip, id->__rb_parent_color)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(parent->__rb_parent_color, integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(above));
                                                        deduce(aligned(above, 8));
                                                    }
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(above) + 1); deduce(aligned(above, 8)); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have parent->__rb_parent_color == address(above) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have id->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(id->__rb_parent_color, parent->__rb_parent_color); close();
                                                    }
                                                    have ((address(above) + 1) & ~3) == address(above) by {
                                                        deduce(aligned(above, 8));
                                                    }
                                                    have (id->__rb_parent_color & ~3) == address(above) by {
                                                        rewrite(id->__rb_parent_color, address(above) + 1); close();
                                                    }
                                                    have ((id->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    let nc = fold(ctx_at(node, root), { model: Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), sibling: sn, up: u });
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm))) by { rewrite(nc.model, Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um)); reveal(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model)); rewrite(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model), plug(um, RbTree::Node(id, above, Color::Black(), nt.model, RbTree::Node(sid, id, Color::Red(), slm, srm)))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm)))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(nc.model, nt.model)));
                                                        rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32));
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm)))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model) == plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm))) by {
                                                        apply(erase_flips_red_all_left_red_step(id, above, sid, slm, srm, um, nt.model)); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), plug(um, RbTree::Node(id, above, Color::Black, nt.model, rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red)))); reveal(rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red)); rewrite(rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red), RbTree::Node(sid, id, Color::Red(), slm, srm)); close();
                                                    }
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm)))); rewrite(plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm))), erase_flips_red_all_result(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model));
                                                        rewrite(Color::Red, pc); close();
                                                    }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm))));
                                                        rewrite(rb_inorder(plug(um, RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm)))), rb_inorder(plug(Context::Left(id, above, Color::Red, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)));
                                                        rewrite(Color::Red, pc); close();
                                                    }
                                                    step(); // Break with a balanced whole tree.
                                                },
                                                Color::Black => {
                                                    have Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um) == Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um) by { rewrite(pc, Color::Black); close(); }
                                                    have ctx_rb(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um)); close(); }
                                                    have rb_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0) == 1 by { rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um)); close(); }
                                                    apply(ctx_erase_case2_left_black_step(above, id, sid, nt.model, slm, srm, um));
                                                    have (parent->__rb_parent_color & 1) == 1 by {
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + 1 by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 1); close();
                                                    }
                                                    have id->__rb_parent_color == address(above) + 1 by close();
                                                    have (id->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um)); close(); }
                                                    have erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um)); close(); }
                                                    let moving_parent_tag = fold(rb_context_tag(id, above), { color: Color::Black });
                                                    step(); // The black parent cannot absorb the deficit.
                                                    step(); // Move the deficit to its parent.
                                                    have node == parent by deduce();
                                                    unfold(moving_parent_tag);
                                                    have node == id by close();
                                                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    step(); // Decode and assign the new parent.
                                                    have parent == at(statement(1).statement(1).statement(2).statement(1).statement(1).statement(2).entry, ((node->__rb_parent_color & ~3) as (struct rb_node *))) by deduce(parent == at(statement(1).statement(1).statement(2).statement(1).statement(1).statement(2).entry, ((node->__rb_parent_color & ~3) as (struct rb_node *))));
                                                    have node == id;
                                                    have parent == above;
                                                    have id->__rb_parent_color == address(above) + (id->__rb_parent_color & 1) by {
                                                        rewrite((id->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    let parent_fold = statement(1).statement(1).statement(2).statement(1).statement(1).statement(3).entry;
                                                    have at(parent_fold, nt.model) == nt.model by close();
                                                    let sub = fold(rb_at(id), { model: RbTree::Node(id, above, Color::Black, nt.model, RbTree::Node(sid, id, Color::Red, slm, srm)), left: nt, right: sn });
                                                    have sub.model == RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)) by close();
                                                    have is_rb(sub.model) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))); close(); }
                                                    have rb_root_black(sub.model) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))); close(); }
                                                    have rb_parent_is(sub.model, parent) == 1 by { rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))); rewrite(parent, above); reveal(rb_parent_is(RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)), above)); rewrite(rb_parent_is(RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)), above), (if above == above { 1 } else { 0 }) as int32); close(); }
                                                    have ctx_rb(u.model, Nat::Succ(black_height(sub.model)), Color::Black) == 1 by { rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))); close(); }
                                                    have rb_tree_parent_consistent(plug(u.model, sub.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(u.model, sub.model))); rewrite(rb_tree_parent_consistent(plug(u.model, sub.model)), (rb_parent_consistent(plug(u.model, sub.model), 0) as int32)); close(); }
                                                    have rb_inorder(plug(u.model, sub.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)));
                                                        rewrite(rb_inorder(plug(um, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)))), rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(parent_fold, nt.model)))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(parent_fold, nt.model)) == erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))) by {
                                                        apply(erase_flips_red_all_left_black_step(id, above, sid, slm, srm, um, at(parent_fold, nt.model))); rewrite(erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(parent_fold, nt.model)), erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red)))); reveal(rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red)); rewrite(rb_recolor(RbTree::Node(sid, id, Color::Black, slm, srm), Color::Red), RbTree::Node(sid, id, Color::Red(), slm, srm)); close();
                                                    }
                                                    have erase_flips_red_all_result(u.model, sub.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(u.model, um); rewrite(sub.model, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm)));
                                                        rewrite(erase_flips_red_all_result(um, RbTree::Node(id, above, Color::Black, at(parent_fold, nt.model), RbTree::Node(sid, id, Color::Red, slm, srm))), erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(parent_fold, nt.model))); close();
                                                    }

                                                    have ctx_node_is(u.model, parent) == 1 by { rewrite(u.model, um); rewrite(parent, above); close(); }
                                                    have u.model == ctx_reroot(u.model, parent) by { rewrite(u.model, um); rewrite(parent, above); close(); }
                                                    have erase_flips_red_all(u.model) == 1 by {
                                                        rewrite(u.model, um);
                                                        have erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um)) == erase_flips_red_all(um) by {
                                                            reveal(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um)));
                                                            rewrite(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um)), ((if Color::Black() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(slm) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match slm { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32));
                                                            rewrite(rb_root_black(slm), 1);
                                                            rewrite(rb_root_black(srm), 1);
                                                            close();
                                                        }
                                                        rewrite(erase_flips_red_all(um), erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um)));
                                                        rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Black, slm, srm), um), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um)); rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); close();
                                                    }
                                                    if parent == 0 {
                                                        match u.model {
                                                            Context::Top => {
                                                                have is_rb_root(sub.model) == 1 by { apply(is_rb_root_from_parts(sub.model)); close(); }
                                                                have plug(u.model, sub.model) == sub.model by { rewrite(u.model, Context::Top); reveal(plug(Context::Top, sub.model)); rewrite(plug(Context::Top, sub.model), sub.model); close(); }
                                                                have erase_flips_red_all_result(u.model, sub.model) == sub.model by { rewrite(u.model, Context::Top); reveal(erase_flips_red_all_result(Context::Top, sub.model)); rewrite(erase_flips_red_all_result(Context::Top, sub.model), sub.model); close(); }
                                                                have is_rb_root(plug(u.model, sub.model)) == 1 by { rewrite(plug(u.model, sub.model), sub.model); close(); }
                                                                have plug(u.model, sub.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                                    rewrite(plug(u.model, sub.model), sub.model); rewrite(sub.model, erase_flips_red_all_result(u.model, sub.model)); close();
                                                                }
                                                                step(); step(); step(); // Null parent: skip continue and break.
                                                            },
                                                            Context::Left(uid, ugp, uc, usm, uum) => {
                                                                have ctx_node_is(Context::Left(uid, ugp, uc, usm, uum), parent) == 1 by { rewrite(Context::Left(uid, ugp, uc, usm, uum), u.model); close(); }
                                                                have parent == uid by { apply(ctx_node_is_left_identity(uid, ugp, uc, usm, uum, parent)); close(); }
                                                                let { sibling: us, up: uu } = unfold(u);
                                                                have parent != 0 by { rewrite(parent, uid); close(); }
                                                                close();
                                                            },
                                                            Context::Right(uid, ugp, uc, usm, uum) => {
                                                                have ctx_node_is(Context::Right(uid, ugp, uc, usm, uum), parent) == 1 by { rewrite(Context::Right(uid, ugp, uc, usm, uum), u.model); close(); }
                                                                have parent == uid by { apply(ctx_node_is_right_identity(uid, ugp, uc, usm, uum, parent)); close(); }
                                                                let { sibling: us, up: uu } = unfold(u);
                                                                have parent != 0 by { rewrite(parent, uid); close(); }
                                                                close();
                                                            },
                                                        }
                                                    } else {
                                                        have u.model != Context::Top by {
                                                            if u.model == Context::Top {
                                                                have ctx_node_is(Context::Top, parent) == 1 by { rewrite(Context::Top, u.model); close(); }
                                                                apply(ctx_node_is_top_null(parent));
                                                                close();
                                                            } else { close(); }
                                                        }
                                                        step(); step(); // A live parent continues with the strict child context.
                                                    }
                                                },
                                            }

                                        } else {
                                            match sr.model ensuring {
                                                owns rs: rb_at(tmp1);
                                                fact rs.model == srm;
                                            } {
                                                RbTree::Empty => {
                                                    have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                    unfold(sr);
                                                    step(); // The null child satisfies the black-child guard.
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Empty); close(); }
                                                },
                                                RbTree::Node(cid, cp, cc, clm, crm) => {
                                                    have srm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(srm, sr.model); close(); }
                                                    have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), srm); close(); }
                                                    apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                    let { left: cl, right: cr } = unfold(sr);
                                                    step(); // The owned black child's tag satisfies the guard.
                                                    have tmp1->rb_left == at(statement(1).statement(1).statement(2).entry, tmp1->rb_left) by close();
                                                    have tmp1->rb_right == at(statement(1).statement(1).statement(2).entry, tmp1->rb_right) by close();
                                                    let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                    have rs.model == srm by { rewrite(srm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                },
                                            }
                                            step(); // Read the sibling's left child.
                                            match sl.model {
                                                RbTree::Empty => {
                                                    have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                                    have rb_root_black(slm) == 1 by { rewrite(slm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                    close();
                                                },
                                                RbTree::Node(iid, ip, ic, ilm, irm) => {
                                                    have slm == RbTree::Node(iid, ip, ic, ilm, irm) by { rewrite(slm, sl.model); close(); }
                                                    have not(rb_root_black(RbTree::Node(iid, ip, ic, ilm, irm)) == 1) by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), slm); close(); }
                                                    apply(outer_nonblack_node_color(iid, ip, ic, ilm, irm));
                                                    have rb_parent_is(RbTree::Node(iid, ip, ic, ilm, irm), sid) == 1 by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), slm); rewrite(sid, parent->rb_right); close(); }
                                                    apply(rb_parent_is_node_parent(iid, ip, ic, ilm, irm, sid));
                                                    have slm == RbTree::Node(iid, sid, Color::Red, ilm, irm) by { rewrite(slm, RbTree::Node(iid, ip, ic, ilm, irm)); rewrite(ip, sid); rewrite(ic, Color::Red); close(); }
                                                    have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                        rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == 1 by {
                                                        rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)));
                                                        rewrite(rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model))); close();
                                                    }
                                                    have erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                        rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }
                                                    have rb_inorder(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                        rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                    }

                                                    have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    have rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    apply(ctx_erase_case3_left_exit(above, id, pc, sid, iid, nt.model, srm, ilm, irm, um));

                                                    apply(ctx_rb_left_sibling(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm), um, Nat::Succ(black_height(nt.model)), Color::Black));
                                                    apply(is_rb_node_left(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm));
                                                    apply(is_rb_red_node_right_child_is_black(iid, sid, ilm, irm));
                                                    let { right: ir, left: il } = unfold(sl);
                                                    have tmp2 == iid;
                                                    have sibling == sid;
                                                    have (iid->__rb_parent_color & 1) == 0 by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                    unfold(saved_parent_tag);
                                                    have ((id->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == ((id->__rb_parent_color & ~3) as (struct rb_node *)) by {
                                                        rewrite(((parent->__rb_parent_color & ~3) as (struct rb_node *)), above);
                                                        rewrite(((id->__rb_parent_color & ~3) as (struct rb_node *)), above); close();
                                                    }
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close(); }
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by {
                                                        rewrite(((parent->__rb_parent_color & ~3) as (struct rb_node *)), ((id->__rb_parent_color & ~3) as (struct rb_node *))); close();
                                                    }
                                                    have sid->rb_right == sibling->rb_right by {
                                                        rewrite(sid, sibling); close();
                                                    }
                                                    have iid->rb_left == tmp2->rb_left by {
                                                        rewrite(iid, tmp2); close();
                                                    }
                                                    have iid->rb_right == tmp2->rb_right by { rewrite(iid, tmp2); close(); }
                                                    let inner_inputs = region(34).entry;
                                                    let kept_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                    let kept_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                                    let kept_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, sid->rb_right)) });
                                                    let kept_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_left)) });
                                                    step(); // The red near child selects case 3.
                                                    step(); // Leave the untaken case-2 body.
                                                    step(); // Read its right child.
                                                    have tmp1 == at(inner_inputs, tmp2->rb_right) by close();
                                                    have tmp1 == at(inner_inputs, iid->rb_right) by {
                                                        rewrite(at(inner_inputs, iid->rb_right), at(inner_inputs, tmp2->rb_right)); close();
                                                    }
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Move that child under the old sibling.
                                                    have sibling->rb_left == tmp1 by deduce();
                                                    let kept_updated_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(tmp1) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Put the old sibling under the red node.
                                                    have tmp2->rb_right == sibling by deduce();
                                                    let kept_updated_near_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(sid) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Update the parent's child link.
                                                    unfold(kept_updated_near_link);
                                                    unfold(kept_updated_sibling_left);
                                                    unfold(kept_parent_tag);
                                                    unfold(kept_parent_left);
                                                    unfold(kept_sibling_right);
                                                    unfold(kept_near_left);
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                    }
                                                    have aligned(sid, 8);
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + color_bit(pc));
                                                        rewrite(at(inner_inputs, parent->__rb_parent_color), address(above) + color_bit(pc)); close();
                                                    }
                                                    have parent->rb_left == node;
                                                    have parent->rb_right == iid;
                                                    have iid->rb_right == sid;
                                                    have sid->rb_left == tmp1;
                                                    have sid->rb_right == at(inner_inputs, sid->rb_right);
                                                    have iid->rb_left == at(inner_inputs, iid->rb_left);
                                                    let first_update = region(212).exit;
                                                    match ir.model ensuring {
                                                        owns first_near: rb_at(tmp1);
                                                        owns parent->rb_left;
                                                        owns parent->rb_right;
                                                        owns iid->rb_left;
                                                        owns iid->rb_right;
                                                        owns sid->rb_left;
                                                        owns sid->rb_right;
                                                        fact first_near.model == rb_reparent(irm, sid);
                                                        fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                        fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above;
                                                        fact parent->rb_left == node;
                                                        fact parent->rb_right == iid;
                                                        fact iid->rb_right == sid;
                                                        fact sid->rb_left == tmp1;
                                                        fact sid->rb_right == at(inner_inputs, sid->rb_right);
                                                        fact iid->rb_left == at(inner_inputs, iid->rb_left);
                                                    } {
                                                        RbTree::Empty => {
                                                            have irm == RbTree::Empty by { rewrite(irm, ir.model); close(); }
                                                            unfold(ir);
                                                            step(); step(); // Select and leave the null grandchild branch.
                                                            let first_near = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have first_near.model == rb_reparent(irm, sid) by { rewrite(irm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, sid)); rewrite(rb_reparent(RbTree::Empty, sid), RbTree::Empty()); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, clm, crm) => {
                                                            have irm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(irm, ir.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), irm); close(); }
                                                            apply(outer_black_node_color(cid, cp, cc, clm, crm));
                                                            let { right: cr, left: cl } = unfold(ir);
                                                            have tmp1 == cid;
                                                            step(); // Enter the nonempty grandchild update.
                                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->__rb_parent_color));
                                                            let parent_links_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(parent->rb_left) });
                                                            let parent_links_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(parent->rb_right) });
                                                            let inner_links_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(iid->rb_left) });
                                                            let inner_links_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(iid->rb_right) });
                                                            let sibling_links_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(sid->rb_left) });
                                                            let sibling_links_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(sid->rb_right) });
                                                            let unchanged_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                            step(); // Store its new black parent word.
                                                            unfold(unchanged_parent_tag);
                                                            unfold(parent_links_left);
                                                            unfold(parent_links_right);
                                                            unfold(inner_links_left);
                                                            unfold(inner_links_right);
                                                            unfold(sibling_links_left);
                                                            unfold(sibling_links_right);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();

                                                            have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                            have cid->__rb_parent_color == (address(sid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == cid, sibling == sid); }
                                                            have cid->__rb_parent_color == address(sid) + 1 by { apply(aligned_or_black_tag(sid)); rewrite(cid->__rb_parent_color, (address(sid) | 1)); close(); }
                                                            have (cid->__rb_parent_color & 1) == 1 by {
                                                                have (address(sid) & 7u64) == 0u64 by { close(); }
                                                                apply(click::integer::uint64_mask_subset(address(sid), 7u64, 1u64));
                                                                rewrite(cid->__rb_parent_color, (address(sid) | 1));
                                                                apply(sets_low_parent_bit(address(sid)));
                                                            }
                                                            have cid->__rb_parent_color == address(sid) + (cid->__rb_parent_color & 1) by { close(); }
                                                            have (cid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                            let first_near = fold(rb_at(tmp1), { model: RbTree::Node(cid, sid, Color::Black, clm, crm), right: cr, left: cl });
                                                            have first_near.model == rb_reparent(irm, sid) by { rewrite(irm, RbTree::Node(cid, cp, cc, clm, crm)); rewrite(cc, Color::Black); reveal(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), sid)); rewrite(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), sid), RbTree::Node(cid, sid, Color::Black(), clm, crm)); close(); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                            have parent->rb_left == node by { close(); }
                                                            have parent->rb_right == iid by { close(); }
                                                            have iid->rb_right == sid by { close(); }
                                                            have sid->rb_left == tmp1 by { close(); }
                                                            have sid->rb_right == at(inner_inputs, sid->rb_right) by { close(); }
                                                            have iid->rb_left == at(inner_inputs, iid->rb_left) by { close(); }
                                                        },
                                                    }
                                                    let callback_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                    let callback_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(tmp1) });
                                                    let callback_new_sibling_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(sid) });
                                                    let callback_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_left)) });
                                                    step(); // The augmentation callback preserves tree fields.
                                                    step(); step(); // Select the new sibling and far child for case 4.
                                                    have tmp1 == sid;
                                                    have sibling == iid;
                                                    have parent->rb_left == node by close();
                                                    have iid->rb_right == sid by close();
                                                    unfold(callback_near_left);
                                                    unfold(callback_new_sibling_link);
                                                    have sid->rb_right == at(inner_inputs, sid->rb_right) by close();
                                                    let outer_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                                    let outer_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, sid->rb_right)) });
                                                    let outer_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(sid) });
                                                    step(); // Read the near child.
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                    let outer_updated_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(tmp2) });
                                                    step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                    have sibling->rb_left == parent by deduce();
                                                    let outer_updated_sibling_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(parent) });
                                                    step(); // Blacken the far child.
                                                    unfold(outer_updated_sibling_link);
                                                    unfold(outer_updated_parent_right);
                                                    unfold(outer_parent_left);
                                                    unfold(outer_near_right);
                                                    unfold(callback_parent_tag);
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                        rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                    }
                                                    have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                    have sid->__rb_parent_color == (address(iid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == sid, sibling == iid); }
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                        rewrite(parent->__rb_parent_color, address(above) + color_bit(pc));
                                                        rewrite(at(inner_inputs, parent->__rb_parent_color), address(above) + color_bit(pc)); close();
                                                    }
                                                    have parent->rb_left == node by close();
                                                    have parent->rb_right == tmp2 by close();
                                                    have sibling->rb_left == parent by close();
                                                    have iid->rb_left == parent by { close(); }
                                                    have sibling->rb_right == tmp1;
                                                    have iid->rb_right == sid by { close(); }
                                                    have id->rb_left == node by { deduce(parent->rb_left == node, parent == id); }
                                                    have aligned(iid, 8) by close();
                                                    have sid->__rb_parent_color == address(iid) + 1 by {
                                                        apply(aligned_or_black_tag(iid)); rewrite(sid->__rb_parent_color, (address(iid) | 1)); close();
                                                    }
                                                    have (sid->__rb_parent_color & 1) == 1 by {
                                                        have (address(iid) & 7u64) == 0u64 by { close(); }
                                                        apply(click::integer::uint64_mask_subset(address(iid), 7u64, 1u64));
                                                        rewrite(sid->__rb_parent_color, (address(iid) | 1));
                                                        apply(sets_low_parent_bit(address(iid)));
                                                    }
                                                    have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by {
                                                        reveal(color_bit(Color::Black));
                                                        rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                    }
                                                    have sid->__rb_parent_color == address(iid) + (sid->__rb_parent_color & 1) by {
                                                        rewrite((sid->__rb_parent_color & 1), 1); close();
                                                    }
                                                    have ((sid->__rb_parent_color & ~3) as (struct rb_node *)) == iid by close();
                                                    let kept_far_tag = fold(rb_context_tag(sid, iid), { color: Color::Black });
                                                    match il.model ensuring {
                                                        owns near: rb_at(tmp2);
                                                        owns iid->rb_left;
                                                        owns iid->rb_right;
                                                        fact near.model == rb_reparent(ilm, parent);
                                                        fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                        fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above;
                                                        fact parent->rb_left == node;
                                                        fact parent->rb_right == tmp2;
                                                        fact iid->rb_left == parent;
                                                        fact iid->rb_right == sid;
                                                    } {
                                                        RbTree::Empty => {
                                                            have ilm == RbTree::Empty by { rewrite(ilm, il.model); close(); }
                                                            unfold(il);
                                                            have tmp2 == 0;
                                                            step(); step(); // Select and complete the empty C arm.
                                                            let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                            have near.model == rb_reparent(ilm, parent) by { rewrite(ilm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                        },
                                                        RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                            have ilm == RbTree::Node(nid, np, nc, nlm, nrm) by { rewrite(ilm, il.model); close(); }
                                                            let { right: nr, left: nl } = unfold(il);
                                                            have tmp2 == nid;
                                                            have tmp2 != 0;
                                                            have separate(memory(sibling->rb_left), memory(tmp2->__rb_parent_color));
                                                            have separate(memory(iid->rb_left), memory(tmp2->__rb_parent_color)) by { rewrite(iid, sibling); close(); }
                                                            have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                            step(); // Select the nonempty near-child parent update.
                                                            have separate(memory(parent->__rb_parent_color), memory(tmp2->__rb_parent_color));
                                                            let near_call_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(parent) });
                                                            let near_call_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(sid) });
                                                            let unchanged_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                            step(rb_set_parent);
                                                            unfold(unchanged_parent_tag);
                                                            unfold(near_call_left);
                                                            unfold(near_call_right);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();

                                                            have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                            }
                                                            have tmp2->__rb_parent_color == (color_bit(nc) | address(parent)) by { rewrite(tmp2->__rb_parent_color, ((at(statement(1).statement(1).statement(7).entry, tmp2->__rb_parent_color) & 1) | address(parent))); rewrite((at(statement(1).statement(1).statement(7).entry, tmp2->__rb_parent_color) & 1), color_bit(nc)); close(); }
                                                            apply(aligned_parent_color_word(parent, nc));
                                                            have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent))); close();
                                                            }
                                                            have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                if color_bit(nc) == 0 { rewrite(color_bit(nc), 0); have aligned(parent, 2) by deduce(aligned(parent, 8)); close(); } else { apply(color_bit_nonzero_is_one(nc)); rewrite(color_bit(nc), 1); deduce(aligned(parent, 8)); }
                                                            }
                                                            have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1) by { rewrite((tmp2->__rb_parent_color & 1), color_bit(nc)); close(); }
                                                            let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), right: nr, left: nl });
                                                            have near.model == rb_reparent(ilm, parent) by { rewrite(ilm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                            have id->rb_left == node;
                                                            have parent->rb_left == node;
                                                            have parent->rb_right == tmp2 by { close(); }
                                                            have iid->rb_left == parent by close();
                                                            have sibling->rb_left == parent by { rewrite(sibling, iid); close(); }
                                                            have iid->rb_right == sid by { close(); }
                                                        },
                                                    }
                                                    unfold(kept_far_tag);
                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                    have parent->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(parent->__rb_parent_color, at(inner_inputs, parent->__rb_parent_color)); close(); }
                                                    have u.model == um by close();
                                                    apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, pc));
                                                    have parent->rb_left == node by close();
                                                    have parent->rb_right == tmp2 by close();
                                                    have iid->rb_left == parent by close();
                                                    have iid->rb_right == sid by close();
                                                    have sid->__rb_parent_color == address(iid) + 1 by close();
                                                    have (sid->__rb_parent_color & 1) == 1 by close();
                                                    have sid->__rb_parent_color == address(iid) + (sid->__rb_parent_color & 1) by close();
                                                    have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by close();
                                                    have ((sid->__rb_parent_color & ~3) as (struct rb_node *)) == iid by close();
                                                    apply(rb_reparent_parent_is(irm, sid));
                                                    unfold(callback_sibling_left);
                                                    unfold(outer_sibling_right);
                                                    have sid->rb_left == at(first_update, tmp1) by close();
                                                    have sid->rb_right == at(inner_inputs, sid->rb_right) by close();
                                                    let far_tree = fold(rb_at(sid), { model: RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), right: rs, left: first_near });
                                                    apply(rb_parent_is_node_of(sid, iid, Color::Black, rb_reparent(irm, sid), srm));
                                                    fold(rb_child_links(iid, parent, sid));
                                                    fold(rb_child_links(parent, node, tmp2));
                                                    let outer_rotation = statement(1).statement(1).statement(8).entry;
                                                    apply(ctx_node_is_identity(u.model, above));
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                    let { after: u } = step(__rb_rotate_set_parents, { c: u });
                                                    have parent->__rb_parent_color == (address(sibling) + 1) by deduce(parent->__rb_parent_color == (address(sibling) + 1));
                                                    step(); // The augmentation callback preserves the tree resources.
                                                    unfold(rb_child_links(iid, parent, sid));
                                                    unfold(rb_child_links(parent, node, tmp2));
                                                    have sibling->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color);
                                                    have iid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                    have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color) by { rewrite(iid->__rb_parent_color, sibling->__rb_parent_color); close(); }
                                                    have iid->__rb_parent_color == address(above) + color_bit(pc) by { rewrite(iid->__rb_parent_color, at(outer_rotation, parent->__rb_parent_color)); close(); }
                                                    have (iid->__rb_parent_color & 1) == color_bit(pc) by {
                                                        rewrite(iid->__rb_parent_color, address(above) + color_bit(pc));
                                                        apply(aligned_parent_color_bit(above, pc)); close();
                                                    }
                                                    have iid->__rb_parent_color == address(above) + (iid->__rb_parent_color & 1) by { rewrite((iid->__rb_parent_color & 1), color_bit(pc)); close(); }
                                                    have parent->__rb_parent_color == address(iid) + 1;
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(iid) + 1); deduce(aligned(iid, 8)); }
                                                    have parent->__rb_parent_color == address(iid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have iid->rb_left == parent by close();
                                                    have iid->rb_right == sid by close();
                                                    let rotated_up = fold(ctx_at(parent, root), { model: Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), sibling: far_tree, up: u });
                                                    have ctx_node_is(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), iid) == 1 by { reveal(ctx_node_is(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), iid)); rewrite(ctx_node_is(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), iid), ((if iid == iid { 1 } else { 0 }) as int32)); close(); }
                                                    apply(ctx_reroot_fixed(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), iid));
                                                    have near.model == rb_reparent(ilm, id) by { rewrite(id, parent); close(); }
                                                    apply(rb_reparent_parent_is(ilm, id));
                                                    have parent->rb_left == node by close();
                                                    have parent->rb_right == tmp2 by close();
                                                    let nc = fold(ctx_at(node, root), { model: Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um)), sibling: near, up: rotated_up });
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm))) by { rewrite(nc.model, Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um))); reveal(plug(Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um)), nt.model)); rewrite(plug(Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um)), nt.model), plug(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black(), rb_reparent(irm, sid), srm), um), RbTree::Node(id, iid, Color::Black(), nt.model, rb_reparent(ilm, id)))); reveal(plug(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)))); rewrite(plug(Context::Left(iid, above, pc, RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm), um), RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id))), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black(), nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black(), rb_reparent(irm, sid), srm)))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm)))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm)))); close(); }
                                                    apply(erase_flips_red_all_left_inner_result(id, above, pc, sid, iid, ilm, irm, srm, um, nt.model));
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm)))); rewrite(plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm))), erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm), um), nt.model)); rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm)))); rewrite(rb_inorder(plug(um, RbTree::Node(iid, above, pc, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(sid, iid, Color::Black, rb_reparent(irm, sid), srm)))), rb_inorder(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, RbTree::Node(iid, sid, Color::Red, ilm, irm), srm), um), nt.model))); rewrite(RbTree::Node(iid, sid, Color::Red, ilm, irm), slm); close(); }
                                                    step(); // Break after both rotations with a balanced whole tree.
                                                },
                                            }
                                        }
                                    } else {
                                            unfold(saved_parent_tag);
                                        match sr.model {
                                            RbTree::Empty => {
                                                have srm == RbTree::Empty by { rewrite(srm, sr.model); close(); }
                                                have rb_root_black(srm) == 1 by { rewrite(srm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                close();
                                            },
                                            RbTree::Node(rid, rp, rc, rlm, rrm) => {
                                                have srm == RbTree::Node(rid, rp, rc, rlm, rrm);
                                                have not(rb_root_black(RbTree::Node(rid, rp, rc, rlm, rrm)) == 1);
                                                apply(outer_nonblack_node_color(rid, rp, rc, rlm, rrm));
                                                have rb_parent_is(RbTree::Node(rid, rp, rc, rlm, rrm), sid) == 1;
                                                apply(rb_parent_is_node_parent(rid, rp, rc, rlm, rrm, sid));
                                                have srm == RbTree::Node(rid, sid, Color::Red, rlm, rrm) by { rewrite(srm, RbTree::Node(rid, rp, rc, rlm, rrm)); rewrite(rp, sid); rewrite(rc, Color::Red); close(); }
                                                have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                                    rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == 1 by {
                                                    rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0) == 1 by {
                                                    reveal(rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)));
                                                    rewrite(rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model))); close();
                                                }
                                                have erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                    rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }
                                                have rb_inorder(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                    rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                                }

                                                have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                have rb_parent_consistent(plug(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                apply(ctx_erase_case4_left_exit(above, id, pc, sid, rid, nt.model, slm, rlm, rrm, um));
                                                let { right: rr, left: rl } = unfold(sr);
                                                have tmp1 == rid;
                                                have sibling == sid;
                                                have (rid->__rb_parent_color & 1) == 0 by { rewrite((rid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                have parent->__rb_parent_color == address(above) + color_bit(pc);
                                                have parent->rb_left == node;
                                                have sibling->rb_right == tmp1;
                                                have sid->rb_right == sibling->rb_right by { rewrite(sid, sibling); close(); }
                                                have sid->rb_right == rid by {
                                                    rewrite(sid->rb_right, sibling->rb_right); rewrite(sibling->rb_right, tmp1); close();
                                                }
                                                have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                                have rid->rb_right == tmp1->rb_right by { rewrite(rid, tmp1); close(); }
                                                have rid->rb_left == tmp1->rb_left by { rewrite(rid, tmp1); close(); }
                                                let direct_far_right = fold(rb_saved_link(&rid->rb_right), { model: RbSavedLink::Link(rid->rb_right) });
                                                let direct_far_left = fold(rb_saved_link(&rid->rb_left), { model: RbSavedLink::Link(rid->rb_left) });
                                                have sid->rb_left == sibling->rb_left by { rewrite(sid, sibling); close(); }
                                                let outer_inputs = statement(1).statement(1).statement(2).entry;
                                                let direct_parent_tag = fold(rb_context_tag(parent, above), { color: pc });
                                                let direct_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                                let direct_sibling_right = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(rid) });
                                                step(); // Select the red far-child branch.
                                                step(); // Leave the untaken cases-2/3 body.
                                                step(); // Read the near child.
                                                have tmp2 == at(outer_inputs, sibling->rb_left) by close();
                                                have tmp2 == at(outer_inputs, sid->rb_left) by {
                                                    rewrite(at(outer_inputs, sid->rb_left), at(outer_inputs, sibling->rb_left)); close();
                                                }
                                                step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                let direct_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(tmp2) });
                                                step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                have sibling->rb_left == parent by deduce();
                                                have sid->rb_left == parent by { rewrite(sid, sibling); close(); }
                                                let direct_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(parent) });
                                                step(); // Reparent and blacken the far child.
                                                have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                have rid->__rb_parent_color == (address(sid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == rid, sibling == sid); }
                                                have aligned(sid, 8) by close();
                                                apply(aligned_parent_word_from_bit(sid, 1));
                                                have rid->__rb_parent_color == address(sid) + 1 by {
                                                    rewrite(rid->__rb_parent_color, (address(sid) | 1)); close();
                                                }
                                                have (rid->__rb_parent_color & 1) == 1 by {
                                                    have (address(sid) & 7u64) == 0u64 by { close(); }
                                                    apply(click::integer::uint64_mask_subset(address(sid), 7u64, 1u64));
                                                    rewrite(rid->__rb_parent_color, (address(sid) | 1));
                                                    apply(sets_low_parent_bit(address(sid)));
                                                }
                                                have (rid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                have rid->__rb_parent_color == address(sid) + (rid->__rb_parent_color & 1) by close();
                                                have ((rid->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                unfold(direct_far_right);
                                                unfold(direct_far_left);
                                                let far_tree = fold(rb_at(rid), { model: RbTree::Node(rid, sid, Color::Black, rlm, rrm), right: rr, left: rl });
                                                match sl.model ensuring {
                                                    owns near: rb_at(tmp2);
                                                    fact near.model == rb_reparent(slm, parent);
                                                } {
                                                    RbTree::Empty => {
                                                        have slm == RbTree::Empty;
                                                        unfold(sl);
                                                        have tmp2 == 0;
                                                        step(); step(); // Select and complete the empty C arm.
                                                        let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                        have near.model == rb_reparent(slm, parent);
                                                    },
                                                    RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                        have slm == RbTree::Node(nid, np, nc, nlm, nrm);
                                                        let { right: nr, left: nl } = unfold(sl);
                                                        have tmp2 == nid;
                                                        have tmp2 != 0;
                                                        have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                        step(); // Select the nonempty near-child parent update.
                                                        step(rb_set_parent);
                                                        have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                            deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                        }
                                                        have tmp2->__rb_parent_color == (color_bit(nc) | address(parent));
                                                        have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                            rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent)));
                                                            apply(aligned_parent_color_word(parent, nc)); close();
                                                        }
                                                        have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                            rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                            apply(aligned_parent_color_bit(parent, nc)); close();
                                                        }
                                                        have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1);
                                                        let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), right: nr, left: nl });
                                                        have near.model == rb_reparent(slm, parent) by { rewrite(slm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                    },
                                                }
                                                unfold(direct_parent_tag);
                                                unfold(direct_parent_left);
                                                unfold(direct_parent_right);
                                                unfold(direct_sibling_right);
                                                unfold(direct_sibling_left);
                                                have parent->__rb_parent_color == address(above) + color_bit(pc) by {
                                                    rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                    rewrite((parent->__rb_parent_color & 1), color_bit(pc)); close();
                                                }
                                                have u.model == um by close();
                                                apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, pc));
                                                apply(rb_parent_is_node_of(rid, sid, Color::Black, rlm, rrm));
                                                fold(rb_child_links(sid, parent, rid));
                                                fold(rb_child_links(parent, node, tmp2));
                                                apply(ctx_node_is_identity(u.model, above));
                                                let { after: u } = step(__rb_rotate_set_parents, { c: u });
                                                have parent->__rb_parent_color == (address(sibling) + 1) by deduce(parent->__rb_parent_color == (address(sibling) + 1));
                                                step(); // The augmentation callback preserves the tree resources.
                                                unfold(rb_child_links(sid, parent, rid));
                                                unfold(rb_child_links(parent, node, tmp2));
                                                have sibling->__rb_parent_color == at(statement(1).statement(1).statement(8).entry, parent->__rb_parent_color);
                                                have sid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                have sid->__rb_parent_color == at(statement(1).statement(1).statement(8).entry, parent->__rb_parent_color);
                                                have sid->__rb_parent_color == address(above) + color_bit(pc);
                                                have (sid->__rb_parent_color & 1) == color_bit(pc) by {
                                                    rewrite(sid->__rb_parent_color, address(above) + color_bit(pc));
                                                    apply(aligned_parent_color_bit(above, pc)); close();
                                                }
                                                have sid->__rb_parent_color == address(above) + (sid->__rb_parent_color & 1);
                                                have parent->__rb_parent_color == address(sid) + 1;
                                                have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(sid) + 1); deduce(aligned(sid, 8)); }
                                                have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1);
                                                have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                have sid->rb_left == parent by close();
                                                have sid->rb_right == rid by close();
                                                let rotated_up = fold(ctx_at(parent, root), { model: Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sibling: far_tree, up: u });
                                                have ctx_node_is(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid) == 1 by { reveal(ctx_node_is(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid)); rewrite(ctx_node_is(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid), ((if sid == sid { 1 } else { 0 }) as int32)); close(); }
                                                apply(ctx_reroot_fixed(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), sid));
                                                have near.model == rb_reparent(slm, id);
                                                apply(rb_reparent_parent_is(slm, id));
                                                have parent->rb_left == node by close();
                                                have parent->rb_right == tmp2 by close();
                                                let nc = fold(ctx_at(node, root), { model: Context::Left(id, sid, Color::Black, rb_reparent(slm, id), Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), sibling: near, up: rotated_up });
                                                have plug(nc.model, nt.model) == plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm))) by { rewrite(nc.model, Context::Left(id, sid, Color::Black, rb_reparent(slm, id), Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um))); reveal(plug(Context::Left(id, sid, Color::Black, rb_reparent(slm, id), Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), nt.model)); rewrite(plug(Context::Left(id, sid, Color::Black, rb_reparent(slm, id), Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um)), nt.model), plug(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black(), rlm, rrm), um), RbTree::Node(id, sid, Color::Black(), nt.model, rb_reparent(slm, id)))); reveal(plug(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)))); rewrite(plug(Context::Left(sid, above, pc, RbTree::Node(rid, sid, Color::Black, rlm, rrm), um), RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id))), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black(), nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black(), rlm, rrm)))); close(); }
                                                have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm)))); close(); }
                                                have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm)))); close(); }
                                                have erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), nt.model) == plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm))) by { reveal(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), nt.model)); rewrite(erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black(), nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black(), rlm, rrm)))); close(); }
                                                have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm)))); rewrite(plug(um, RbTree::Node(sid, above, pc, RbTree::Node(id, sid, Color::Black, nt.model, rb_reparent(slm, id)), RbTree::Node(rid, sid, Color::Black, rlm, rrm))), erase_flips_red_all_result(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Black, slm, RbTree::Node(rid, sid, Color::Red, rlm, rrm)), um), nt.model)); rewrite(RbTree::Node(rid, sid, Color::Red, rlm, rrm), srm); close(); }
                                                have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty));
                                                step(); // Break with a balanced context around the unchanged focus.

                                            },
                                        }
                                    }


                                },
                                Color::Red => {
                                    have at(iteration, c.model) == c.model by { close(); }
                                    have at(iteration, c.model) == Context::Left(id, above, pc, sm, um) by { rewrite(at(iteration, c.model), c.model); close(); }
                                    let { sibling: s, up: u } = unfold(c);
                                    let saved_red_parent_tag = fold(rb_context_tag(id, above), { color: pc });
                                    have aligned(id, 8) by { rewrite(id, parent); close(); }
                                    have rb_parent_is(RbTree::Node(sid, sp, sc, slm, srm), id) == 1 by {
                                        rewrite(RbTree::Node(sid, sp, sc, slm, srm), sm); rewrite(id, parent); close();
                                    }
                                    apply(rb_parent_is_node_parent(sid, sp, sc, slm, srm, id));
                                    have s.model == RbTree::Node(sid, id, Color::Red, slm, srm) by {
                                        rewrite(s.model, sm); rewrite(sm, RbTree::Node(sid, sp, sc, slm, srm));
                                        rewrite(sp, id); rewrite(sc, Color::Red); close();
                                    }
                                    have sm == RbTree::Node(sid, id, Color::Red, slm, srm) by {
                                        rewrite(sm, RbTree::Node(sid, sp, sc, slm, srm)); rewrite(sp, id); rewrite(sc, Color::Red); close();
                                    }
                                    have at(iteration, c.model) == Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Red, slm, srm), um) by {
                                        rewrite(at(iteration, c.model), Context::Left(id, above, pc, sm, um)); rewrite(sm, RbTree::Node(sid, id, Color::Red, slm, srm)); close();
                                    }
                                    let { left: sl, right: sr } = unfold(s);
                                    step(); // Read the right sibling.
                                    let focus_split = region(6).exit;
                                    match t.model ensuring {
                                        owns nt: rb_at(node);
                                        fact nt.model == at(focus_split, t.model);
                                    } {
                                        RbTree::Empty => {
                                            have at(focus_split, t.model) == t.model by { close(); }
                                            have at(focus_split, t.model) == RbTree::Empty by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            unfold(t);
                                            step(); // The nonnull sibling differs from the null focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Empty });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Empty); rewrite(at(focus_split, t.model), RbTree::Empty); close(); }
                                        },
                                        RbTree::Node(tid, tp, tc, tlm, trm) => {
                                            have at(focus_split, t.model) == t.model by { close(); }
                                            have at(focus_split, t.model) == RbTree::Node(tid, tp, tc, tlm, trm) by { rewrite(at(focus_split, t.model), t.model); close(); }
                                            let { left: tl, right: tr } = unfold(t);
                                            step(); // Separate subtrees distinguish the sibling from the focus.
                                            let nt = fold(rb_at(node), { model: RbTree::Node(tid, tp, tc, tlm, trm), left: tl, right: tr });
                                            have nt.model == at(focus_split, t.model) by { rewrite(nt.model, RbTree::Node(tid, tp, tc, tlm, trm)); rewrite(at(focus_split, t.model), RbTree::Node(tid, tp, tc, tlm, trm)); close(); }
                                        },
                                    }
                                    have at(iteration, id->rb_right) == sid by close();
                                    have parent->rb_right == at(iteration, id->rb_right) by { rewrite(parent, id); close(); }
                                    have sibling == parent->rb_right by close();
                                    have parent->rb_right == sid by close();
                                    have sibling == sid by close();
                                    have is_rb(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_root_black(nt.model) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    have rb_parent_is(nt.model, parent) == 1 by { rewrite(nt.model, at(focus_split, t.model)); close(); }

                                    have ctx_rb(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Red, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Red, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close(); }
                                    apply(ctx_erase_case1_left_parent_black(above, id, pc, sid, slm, srm, um, Nat::Succ(black_height(nt.model))));
                                    have Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um) == at(iteration, c.model) by { rewrite(at(iteration, c.model), Context::Left(id, above, pc, RbTree::Node(sid, id, Color::Red, slm, srm), um)); rewrite(pc, Color::Black); close(); }
                                    have ctx_rb(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by {
                                        rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_tree_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model)) == 1 by {
                                        rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model), 0) == 1 by {
                                        reveal(rb_tree_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model)));
                                        rewrite(rb_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model), 0), rb_tree_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model))); close();
                                    }
                                    have erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                        rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    have rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                        rewrite(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um), at(iteration, c.model)); rewrite(nt.model, at(focus_split, t.model)); close();
                                    }
                                    match sl.model {
                                        RbTree::Empty => {
                                            have slm == RbTree::Empty by { rewrite(slm, sl.model); close(); }
                                            have erase_flips_red_all(at(iteration, c.model)) == 0 by { rewrite(at(iteration, c.model), Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um)); rewrite(slm, RbTree::Empty); reveal(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Empty, srm), um))); rewrite(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Empty, srm), um)), ((if Color::Red() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(RbTree::Empty()) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match RbTree::Empty() { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32)); close(); }
                                            have not(erase_flips_red_all(at(iteration, c.model)) == 1) by { rewrite(erase_flips_red_all(at(iteration, c.model)), 0); close(); }
                                            close();
                                        },
                                        RbTree::Node(zid, zp, zc, zlm, zrm) => {
                                            have slm == RbTree::Node(zid, zp, zc, zlm, zrm) by { rewrite(slm, sl.model); close(); }
                                            have zc == Color::Black by {
                                                if zc == Color::Black { close(); } else {
                                                    have erase_flips_red_all(at(iteration, c.model)) == 0 by { rewrite(at(iteration, c.model), Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, slm, srm), um)); rewrite(slm, RbTree::Node(zid, zp, zc, zlm, zrm)); reveal(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, zp, zc, zlm, zrm), srm), um))); rewrite(erase_flips_red_all(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, zp, zc, zlm, zrm), srm), um)), ((if Color::Red() == Color::Black() { (if rb_root_black(srm) == 1 { (if rb_root_black(RbTree::Node(zid, zp, zc, zlm, zrm)) == 1 { match Color::Black() { Color::Red() => 1, Color::Black() => erase_flips_red_all(um) } } else { 1 }) } else { 1 }) } else { match RbTree::Node(zid, zp, zc, zlm, zrm) { RbTree::Empty() => 0, RbTree::Node(nid, np, nc, nl, nr) => (if nc == Color::Black() { 1 } else { 0 }) } }) as int32)); close(); }
                                                    have not(erase_flips_red_all(at(iteration, c.model)) == 1) by { rewrite(erase_flips_red_all(at(iteration, c.model)), 0); close(); }
                                                    close();
                                                }
                                            }
                                            have rb_parent_is(RbTree::Node(zid, zp, zc, zlm, zrm), sid) == 1 by { rewrite(RbTree::Node(zid, zp, zc, zlm, zrm), slm); rewrite(sid, parent->rb_right); close(); }
                                            apply(rb_parent_is_node_parent(zid, zp, zc, zlm, zrm, sid));
                                            have slm == RbTree::Node(zid, sid, Color::Black, zlm, zrm) by { rewrite(slm, RbTree::Node(zid, zp, zc, zlm, zrm)); rewrite(zp, sid); rewrite(zc, Color::Black); close(); }
                                            have ctx_rb(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                            have rb_parent_consistent(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model), 0) == 1 by { rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                            apply(ctx_erase_case1_left_step(above, id, sid, nt.model, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm, um));
                                            have rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id) == RbTree::Node(zid, id, Color::Black, zlm, zrm) by { reveal(rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); rewrite(rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id), RbTree::Node(zid, id, Color::Black(), zlm, zrm)); close(); }
                                            have ctx_rb(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have rb_parent_consistent(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)) == rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model)) by { rewrite(RbTree::Node(zid, id, Color::Black, zlm, zrm), rb_reparent(RbTree::Node(zid, sid, Color::Black, zlm, zrm), id)); close(); }
                                            have sibling == sid by { close(); }
                                            have parent->rb_right == sid by { close(); }
                                            have aligned(sid, 8) by { close(); }
                                            have (sid->__rb_parent_color & 1) == 0 by { rewrite((sid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            unfold(saved_red_parent_tag);
                                            have (parent->__rb_parent_color & 1) == color_bit(pc) by close();
                                            have (parent->__rb_parent_color & 1) == 1 by { rewrite((parent->__rb_parent_color & 1), color_bit(pc)); rewrite(pc, Color::Black); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have parent->__rb_parent_color == address(above) + 1 by { rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                            have parent->__rb_parent_color == address(above) + color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have u.model == um by { close(); }
                                            apply(ctx_parent_word_from_color(u.model, above, parent->__rb_parent_color, Color::Black));
                                            have sid->rb_right == parent->rb_right->rb_right by close();
                                            let far_link = fold(rb_saved_link(&sid->rb_right), { model: RbSavedLink::Link(parent->rb_right->rb_right) });
                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                            let red_parent_tag = fold(rb_context_tag(parent, above), { color: Color::Black });
                                            let red_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                            step(); // Enter case 1 for the red sibling.
                                            step(); // Read its near child.
                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child under the parent.
                                            have parent->rb_right == tmp1 by deduce(parent == id);
                                            let red_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(tmp1) });
                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the old sibling.
                                            have sibling->rb_left == parent by deduce();
                                            let red_sibling_left = fold(rb_saved_link(&sid->rb_left), { model: RbSavedLink::Link(parent) });
                                            let { right: zr, left: zl } = unfold(sl);
                                            have tmp1 == zid by close();
                                            have separate(memory(tmp1->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            have separate(memory(tmp1->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            step(rb_set_parent_color); // Set the near child's black parent word.
                                            have separate(statement(1).statement(1).statement(0).statement(3).footprint, memory(tmp1->rb_right)) by {
                                                close();
                                            }
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(0).statement(3).entry, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(0).statement(3));
                                            }
                                            have separate(statement(1).statement(1).statement(0).statement(3).footprint, memory(tmp1->rb_left)) by {
                                                close();
                                            }
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(0).statement(3).entry, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(0).statement(3));
                                            }
                                            have tmp1 == zid by { close(); }
                                            have tmp1->__rb_parent_color == (address(parent) | 1) by deduce(tmp1->__rb_parent_color == (address(parent) | 1));
                                            have zid->__rb_parent_color == (address(id) | 1) by { deduce(tmp1->__rb_parent_color == (address(parent) | 1), tmp1 == zid, parent == id); }
                                            have zid->__rb_parent_color == address(id) + 1 by { apply(aligned_or_black_tag(id)); rewrite(zid->__rb_parent_color, (address(id) | 1)); close(); }
                                            have (zid->__rb_parent_color & 1) == 1 by {
                                                have (address(id) & 7u64) == 0u64 by { close(); }
                                                apply(click::integer::uint64_mask_subset(address(id), 7u64, 1u64));
                                                rewrite(zid->__rb_parent_color, (address(id) | 1));
                                                apply(sets_low_parent_bit(address(id)));
                                            }
                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have zid->__rb_parent_color == address(id) + (zid->__rb_parent_color & 1) by { close(); }
                                            let kept_near_tag = fold(rb_context_tag(tmp1, id), { color: Color::Black });
                                            unfold(red_parent_right);
                                            unfold(red_parent_left);
                                            unfold(red_sibling_left);
                                            unfold(red_parent_tag);
                                            have parent->__rb_parent_color == address(above) + 1 by {
                                                rewrite(parent->__rb_parent_color, address(above) + (parent->__rb_parent_color & 1));
                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Black)); reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close();
                                            }
                                            have parent->rb_right == zid by { close(); }
                                            have parent->rb_left == node by { close(); }
                                            have sid->rb_left == parent by { close(); }
                                            fold(rb_written_left_link(sid, parent));
                                            fold(rb_child_links(parent, node, zid));
                                            have separate(u, memory(tmp1->rb_right)) by close();
                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            have separate(memory(sibling->__rb_parent_color), memory(tmp1->rb_right)) by close();
                                            have separate(u, memory(tmp1->rb_left)) by close();
                                            have separate(memory(parent->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            have separate(memory(sibling->__rb_parent_color), memory(tmp1->rb_left)) by close();
                                            let red_rotation = statement(1).statement(1).statement(0).statement(4).entry;
                                            have separate(memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_right)) by close();
                                            have separate(memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_left)) by close();
                                            apply(ctx_node_is_identity(u.model, above));
                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == above by close();
                                            let { after: u_after } = step(__rb_rotate_set_parents, { c: u });
                                            have parent->__rb_parent_color == address(sibling) by deduce(parent->__rb_parent_color == address(sibling));
                                            have contains((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_right as (uint64 *))[0]), statement(1).statement(1).statement(0).statement(4).footprint) by close();
                                            apply(separation::separate_star(at(red_rotation, u), memory(parent->__rb_parent_color), memory(tmp1->rb_right)));
                                            apply(separation::separate_star(at(red_rotation, u) * memory(parent->__rb_parent_color), memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_right)));
                                            apply(separation::contains_refl(memory(tmp1->rb_right)));
                                            apply(separation::separate_restrict((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_right), statement(1).statement(1).statement(0).statement(4).footprint, memory(tmp1->rb_right)));
                                            have tmp1->rb_right == at(red_rotation, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(0).statement(4));
                                            }
                                            have contains((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_right as (uint64 *))[0]), statement(1).statement(1).statement(0).statement(4).footprint) by close();
                                            apply(separation::separate_star(at(red_rotation, u), memory(parent->__rb_parent_color), memory(tmp1->rb_left)));
                                            apply(separation::separate_star(at(red_rotation, u) * memory(parent->__rb_parent_color), memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_left)));
                                            apply(separation::contains_refl(memory(tmp1->rb_left)));
                                            apply(separation::separate_restrict((at(red_rotation, u) * memory(parent->__rb_parent_color)) * memory(at(iteration, id->rb_right as (uint64 *))[0]), memory(tmp1->rb_left), statement(1).statement(1).statement(0).statement(4).footprint, memory(tmp1->rb_left)));
                                            have tmp1->rb_left == at(red_rotation, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(0).statement(4));
                                            }
                                            step(); // The callback preserves all tree resources.
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(0).statement(5).entry, tmp1->rb_right) by close();
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(0).statement(5).entry, tmp1->rb_left) by close();
                                            unfold(far_link);
                                            unfold(rb_written_left_link(sid, parent));
                                            unfold(rb_child_links(parent, node, zid));
                                            have sibling->__rb_parent_color == at(red_rotation, parent->__rb_parent_color) by { close(); }
                                            have sid->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                            have sid->__rb_parent_color == at(red_rotation, parent->__rb_parent_color) by { rewrite(sid->__rb_parent_color, sibling->__rb_parent_color); close(); }
                                            have sid->__rb_parent_color == address(above) + 1 by { rewrite(sid->__rb_parent_color, at(red_rotation, parent->__rb_parent_color)); close(); }
                                            have (sid->__rb_parent_color & 1) == 1 by { rewrite(sid->__rb_parent_color, address(above) + 1); deduce(aligned(above, 8)); }
                                            have (sid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                            have sid->__rb_parent_color == address(above) + (sid->__rb_parent_color & 1) by { rewrite((sid->__rb_parent_color & 1), 1); close(); }
                                            have parent->__rb_parent_color == address(sibling) by { close(); }
                                            have parent->__rb_parent_color == address(sid) by { rewrite(sid, sibling); close(); }
                                            have (parent->__rb_parent_color & 1) == 0 by { rewrite(parent->__rb_parent_color, address(sid)); deduce(aligned(sid, 8)); }
                                            have (parent->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                            have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 0); close(); }
                                            have sid->rb_left == parent by { close(); }
                                            have sid->rb_right == at(statement(1).statement(1).statement(0).entry, parent->rb_right->rb_right) by close();
                                            let red_up = fold(ctx_at(parent, root), { model: Context::Left(sid, above, Color::Black, srm, um), sibling: sr, up: u_after });
                                            have ctx_node_is(Context::Left(sid, above, Color::Black, srm, um), sid) == 1 by { reveal(ctx_node_is(Context::Left(sid, above, Color::Black, srm, um), sid)); rewrite(ctx_node_is(Context::Left(sid, above, Color::Black, srm, um), sid), ((if sid == sid { 1 } else { 0 }) as int32)); close(); }
                                            apply(ctx_reroot_fixed(Context::Left(sid, above, Color::Black, srm, um), sid));
                                            have separate(memory(*(&sibling)), memory(tmp1->rb_right)) by close();
                                            have separate(memory(*(&sibling)), memory(tmp1->rb_left)) by close();
                                            step(); // The near node becomes the new sibling.
                                            have separate(statement(1).statement(1).statement(0).statement(6).footprint, memory(tmp1->rb_right)) by {
                                                close();
                                            }
                                            have tmp1->rb_right == at(statement(1).statement(1).statement(0).statement(6).entry, tmp1->rb_right) by {
                                                preserve(memory(tmp1->rb_right), statement(1).statement(1).statement(0).statement(6));
                                            }
                                            have separate(statement(1).statement(1).statement(0).statement(6).footprint, memory(tmp1->rb_left)) by {
                                                close();
                                            }
                                            have tmp1->rb_left == at(statement(1).statement(1).statement(0).statement(6).entry, tmp1->rb_left) by {
                                                preserve(memory(tmp1->rb_left), statement(1).statement(1).statement(0).statement(6));
                                            }
                                            have sibling == zid by { close(); }
                                            let red_deficit_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                            unfold(kept_near_tag);
                                            have separate(memory(*(&tmp1)), memory(sibling->rb_right)) by close();
                                            have separate(memory(*(&tmp1)), memory(sibling->rb_left)) by close();
                                            step(); // Read the new sibling's far child.
                                            have separate(statement(1).statement(1).statement(1).footprint, memory(sibling->rb_right)) by {
                                                close();
                                            }
                                            have sibling->rb_right == at(statement(1).statement(1).statement(1).entry, sibling->rb_right) by {
                                                preserve(memory(sibling->rb_right), statement(1).statement(1).statement(1));
                                            }
                                            have separate(statement(1).statement(1).statement(1).footprint, memory(sibling->rb_left)) by {
                                                close();
                                            }
                                            have sibling->rb_left == at(statement(1).statement(1).statement(1).entry, sibling->rb_left) by {
                                                preserve(memory(sibling->rb_left), statement(1).statement(1).statement(1));
                                            }
                                            if rb_root_black(zrm) == 1 {
                                                if rb_root_black(zlm) == 1 {
                                                    apply(ctx_erase_case2_left_red_exit(sid, id, zid, nt.model, zlm, zrm, Context::Left(sid, above, Color::Black, srm, um)));
                                                    unfold(red_deficit_tag);
                                                    fold(rb_red_parent_tag(parent, sid));
                                                    match zr.model ensuring {
                                                        owns rs: rb_at(tmp1);
                                                        fact rs.model == zrm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zrm == RbTree::Empty by { rewrite(zrm, zr.model); close(); }
                                                            unfold(zr);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have rs.model == zrm by { rewrite(zrm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, clm, crm) => {
                                                            have zrm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(zrm, zr.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), zrm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                            let { left: cl, right: cr } = unfold(zr);
                                                            have (tmp1->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp1->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp1->rb_left == at(statement(1).statement(1).statement(2).entry, tmp1->rb_left) by close();
                                                            have tmp1->rb_right == at(statement(1).statement(1).statement(2).entry, tmp1->rb_right) by close();
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                            have rs.model == zrm by { rewrite(zrm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                        },
                                                    }
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_right)) by close();
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_left)) by close();
                                                    step(); // Read the sibling's left child.
                                                    have separate(statement(1).statement(1).statement(2).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(2).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(2).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(2).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(2).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(2).statement(0));
                                                    }
                                                    match zl.model ensuring {
                                                        owns ls: rb_at(tmp2);
                                                        fact ls.model == zlm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zlm == RbTree::Empty by { rewrite(zlm, zl.model); close(); }
                                                            unfold(zl);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let ls = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                            have ls.model == zlm by { rewrite(zlm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, clm, crm) => {
                                                            have zlm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(zlm, zl.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), zlm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                            let { left: cl, right: cr } = unfold(zl);
                                                            have (tmp2->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp2->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp2->rb_left == at(statement(1).statement(1).statement(2).statement(1).entry, tmp2->rb_left) by close();
                                                            have tmp2->rb_right == at(statement(1).statement(1).statement(2).statement(1).entry, tmp2->rb_right) by close();
                                                            let ls = fold(rb_at(tmp2), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                            have ls.model == zlm by { rewrite(zlm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                        },
                                                    }
                                                    have separate(memory(sibling->__rb_parent_color), memory(sibling->rb_right)) by close();
                                                    have separate(memory(sibling->__rb_parent_color), memory(sibling->rb_left)) by close();
                                                    step(); // Recolor the sibling red, preserving its parent.
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(2).statement(1).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(2).statement(1).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(2).statement(1).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(2).statement(1).statement(0));
                                                    }
                                                    have zid->__rb_parent_color == address(id) by { rewrite(id, parent); close(); }
                                                    have (zid->__rb_parent_color & 1) == 0 by { rewrite(zid->__rb_parent_color, address(id)); deduce(aligned(id, 8)); }
                                                    have (zid->__rb_parent_color & 1) == color_bit(Color::Red) by { reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                    have zid->__rb_parent_color == address(id) + (zid->__rb_parent_color & 1) by { rewrite((zid->__rb_parent_color & 1), 0); rewrite(zid->__rb_parent_color, address(id)); close(); }
                                                    let sn = fold(rb_at(sibling), { model: RbTree::Node(zid, id, Color::Red, zlm, zrm), left: ls, right: rs });
                                                    have rb_parent_is(nt.model, id) == 1 by { rewrite(id, parent); close(); }
                                                    have rb_parent_is(sn.model, id) == 1 by { rewrite(sn.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)); reveal(rb_parent_is(RbTree::Node(zid, id, Color::Red, zlm, zrm), id)); rewrite(rb_parent_is(RbTree::Node(zid, id, Color::Red, zlm, zrm), id), ((if id == id { 1 } else { 0 }) as int32)); close(); }
                                                    unfold(rb_red_parent_tag(parent, sid));
                                                    have parent->__rb_parent_color == address(sid) by { close(); }
                                                    have (parent->__rb_parent_color & 1) == 0 by { rewrite(parent->__rb_parent_color, address(sid)); deduce(aligned(sid, 8)); }
                                                    let red_flip = statement(1).statement(1).statement(2).statement(1).statement(1).entry;
                                                    have at(red_flip, parent->__rb_parent_color) == address(sid) by close();
                                                    have separate(memory(parent->__rb_parent_color), memory(parent->rb_right)) by close();
                                                    have separate(memory(parent->__rb_parent_color), memory(parent->rb_left)) by close();
                                                    step(); step(); // Select the red parent and blacken it.
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(1).statement(0).footprint, memory(parent->rb_right)) by {
                                                        close();
                                                    }
                                                    have parent->rb_right == at(red_flip, parent->rb_right) by {
                                                        preserve(memory(parent->rb_right), statement(1).statement(1).statement(2).statement(1).statement(1).statement(0));
                                                    }
                                                    have parent->rb_right == zid by { rewrite(parent->rb_right, at(red_flip, parent->rb_right)); close(); }
                                                    have separate(statement(1).statement(1).statement(2).statement(1).statement(1).statement(0).footprint, memory(parent->rb_left)) by {
                                                        close();
                                                    }
                                                    have parent->rb_left == at(red_flip, parent->rb_left) by {
                                                        preserve(memory(parent->rb_left), statement(1).statement(1).statement(2).statement(1).statement(1).statement(0));
                                                    }
                                                    have parent->rb_left == node by { rewrite(parent->rb_left, at(red_flip, parent->rb_left)); close(); }
                                                    // State the C word addition first, then its exact value.
                                                    have parent->__rb_parent_color == integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64) by {
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64); close();
                                                    }
                                                    have parent->__rb_parent_color == address(sid) + 1 by {
                                                        rewrite(parent->__rb_parent_color, integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        reveal(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64));
                                                        rewrite(integer::uint64_wrapping_add(at(red_flip, parent->__rb_parent_color), 1u64), ((at(red_flip, parent->__rb_parent_color) as uint64) + 1u64) as uint64);
                                                        rewrite(at(red_flip, parent->__rb_parent_color), address(sid));
                                                        deduce(aligned(sid, 8));
                                                    }
                                                    have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(sid) + 1); deduce(aligned(sid, 8)); }
                                                    have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                    have parent->__rb_parent_color == address(sid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                    have ((address(sid) + 1) & ~3) == address(sid) by {
                                                        deduce(aligned(sid, 8));
                                                    }
                                                    have (parent->__rb_parent_color & ~3) == address(sid) by {
                                                        rewrite(parent->__rb_parent_color, address(sid) + 1); close();
                                                    }
                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                    let nc = fold(ctx_at(node, root), { model: Context::Left(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), sibling: sn, up: red_up });
                                                    have plug(nc.model, nt.model) == plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm))) by { rewrite(nc.model, Context::Left(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um))); reveal(plug(Context::Left(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)); rewrite(plug(Context::Left(id, sid, Color::Black, RbTree::Node(zid, id, Color::Red, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model), plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(id, sid, Color::Black(), nt.model, RbTree::Node(zid, id, Color::Red(), zlm, zrm)))); close(); }
                                                    have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))); close(); }
                                                    have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by {
                                                        reveal(rb_tree_parent_consistent(plug(nc.model, nt.model)));
                                                        rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32));
                                                        rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))); close();
                                                    }
                                                    have plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm))) == plug(um, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)), srm)) by { reveal(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))); rewrite(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm))), plug(um, RbTree::Node(sid, above, Color::Black(), RbTree::Node(id, sid, Color::Black(), nt.model, RbTree::Node(zid, id, Color::Red(), zlm, zrm)), srm))); close(); }
                                                    have plug(nc.model, nt.model) == plug(um, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)), srm)) by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))); close(); }
                                                    apply(erase_flips_red_all_left_red_result(id, above, sid, zid, srm, zlm, zrm, um, nt.model));
                                                    have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(um, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)), srm))); rewrite(plug(um, RbTree::Node(sid, above, Color::Black, RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)), srm)), erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model)); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                    have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))); rewrite(rb_inorder(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(id, sid, Color::Black, nt.model, RbTree::Node(zid, id, Color::Red, zlm, zrm)))), rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model))); rewrite(rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model))); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                    step(); // The red-parent color flip completes the repair.

                                                } else {

                                                    match zr.model ensuring {
                                                        owns rs: rb_at(tmp1);
                                                        fact rs.model == zrm;
                                                    } {
                                                        RbTree::Empty => {
                                                            have zrm == RbTree::Empty by { rewrite(zrm, zr.model); close(); }
                                                            unfold(zr);
                                                            step(); // The null child satisfies the black-child guard.
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                            have rs.model == zrm by { rewrite(zrm, RbTree::Empty); close(); }
                                                        },
                                                        RbTree::Node(cid, cp, cc, clm, crm) => {
                                                            have zrm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(zrm, zr.model); close(); }
                                                            have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), zrm); close(); }
                                                            apply(rb_root_black_node_color_bit(cid, cp, cc, clm, crm));
                                                            let { left: cl, right: cr } = unfold(zr);
                                                            have (tmp1->__rb_parent_color & 1) == 1 by {
                                                                rewrite((tmp1->__rb_parent_color & 1), color_bit(cc));
                                                                rewrite(color_bit(cc), 1);
                                                                close();
                                                            }
                                                            step(); // The owned black child's tag satisfies the guard.
                                                            have tmp1->rb_left == at(statement(1).statement(1).statement(2).entry, tmp1->rb_left) by close();
                                                            have tmp1->rb_right == at(statement(1).statement(1).statement(2).entry, tmp1->rb_right) by close();
                                                            let rs = fold(rb_at(tmp1), { model: RbTree::Node(cid, cp, cc, clm, crm), left: cl, right: cr });
                                                            have rs.model == zrm by { rewrite(zrm, RbTree::Node(cid, cp, cc, clm, crm)); close(); }
                                                        },
                                                    }
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_right)) by close();
                                                    have separate(memory(((&tmp2) as (uint8 *))[0..8]), memory(sibling->rb_left)) by close();
                                                    step(); // Read the sibling's left child.
                                                    have separate(statement(1).statement(1).statement(2).statement(0).footprint, memory(sibling->rb_right)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_right == at(statement(1).statement(1).statement(2).statement(0).entry, sibling->rb_right) by {
                                                        preserve(memory(sibling->rb_right), statement(1).statement(1).statement(2).statement(0));
                                                    }
                                                    have separate(statement(1).statement(1).statement(2).statement(0).footprint, memory(sibling->rb_left)) by {
                                                        close();
                                                    }
                                                    have sibling->rb_left == at(statement(1).statement(1).statement(2).statement(0).entry, sibling->rb_left) by {
                                                        preserve(memory(sibling->rb_left), statement(1).statement(1).statement(2).statement(0));
                                                    }
                                                    match zl.model {
                                                        RbTree::Empty => {
                                                            have zlm == RbTree::Empty by { rewrite(zlm, zl.model); close(); }
                                                            have rb_root_black(zlm) == 1 by { rewrite(zlm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                            close();
                                                        },
                                                        RbTree::Node(iid, ip, ic, ilm, irm) => {
                                                            have zlm == RbTree::Node(iid, ip, ic, ilm, irm) by { rewrite(zlm, zl.model); close(); }
                                                            have not(rb_root_black(RbTree::Node(iid, ip, ic, ilm, irm)) == 1) by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), zlm); close(); }
                                                            apply(outer_nonblack_node_color(iid, ip, ic, ilm, irm));
                                                            have rb_parent_is(RbTree::Node(iid, ip, ic, ilm, irm), zid) == 1 by { rewrite(RbTree::Node(iid, ip, ic, ilm, irm), zlm); rewrite(zid, parent->rb_right); close(); }
                                                            apply(rb_parent_is_node_parent(iid, ip, ic, ilm, irm, zid));
                                                            have zlm == RbTree::Node(iid, zid, Color::Red, ilm, irm) by { rewrite(zlm, RbTree::Node(iid, ip, ic, ilm, irm)); rewrite(ip, zid); rewrite(ic, Color::Red); close(); }
                                                            have ctx_rb(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), Context::Left(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zlm); close(); }
                                                            have rb_parent_consistent(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zlm); close(); }
                                                            apply(ctx_erase_case3_left_exit(sid, id, Color::Red, zid, iid, nt.model, zrm, ilm, irm, Context::Left(sid, above, Color::Black, srm, um)));

                                                            apply(ctx_rb_left_sibling(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), Context::Left(sid, above, Color::Black, srm, um), Nat::Succ(black_height(nt.model)), Color::Black));
                                                            apply(is_rb_node_left(zid, id, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm));
                                                            apply(is_rb_red_node_right_child_is_black(iid, zid, ilm, irm));
                                                            let { right: ir, left: il } = unfold(zl);
                                                            have tmp2 == iid;
                                                            have sibling == zid;
                                                            have (iid->__rb_parent_color & 1) == 0 by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                            unfold(red_deficit_tag);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1)); rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close(); }
                                                            have iid->rb_left == tmp2->rb_left by {
                                                                rewrite(iid, tmp2); close();
                                                            }
                                                            have iid->rb_right == tmp2->rb_right by { rewrite(iid, tmp2); close(); }
                                                            let inner_inputs = region(34).entry;
                                                            let kept_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                            let kept_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                                            let kept_sibling_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, zid->rb_right)) });
                                                            let kept_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_left)) });
                                                            step(); // The red near child selects case 3.
                                                            step(); // Leave the untaken case-2 body.
                                                            step(); // Read its right child.
                                                            have tmp1 == at(inner_inputs, tmp2->rb_right) by close();
                                                            have tmp1 == at(inner_inputs, iid->rb_right) by {
                                                                rewrite(at(inner_inputs, iid->rb_right), at(inner_inputs, tmp2->rb_right)); close();
                                                            }
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Move that child under the old sibling.
                                                            have sibling->rb_left == tmp1 by deduce();
                                                            let kept_updated_sibling_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(tmp1) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Put the old sibling under the red node.
                                                            have tmp2->rb_right == sibling by deduce();
                                                            let kept_updated_near_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(zid) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Update the parent's child link.
                                                            unfold(kept_updated_near_link);
                                                            unfold(kept_updated_sibling_left);
                                                            unfold(kept_parent_tag);
                                                            unfold(kept_parent_left);
                                                            unfold(kept_sibling_right);
                                                            unfold(kept_near_left);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                            }
                                                            have aligned(zid, 8);
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                            have parent->rb_left == node;
                                                            have parent->rb_right == iid;
                                                            have iid->rb_right == zid;
                                                            have zid->rb_left == tmp1;
                                                            have zid->rb_right == at(inner_inputs, zid->rb_right);
                                                            have iid->rb_left == at(inner_inputs, iid->rb_left);
                                                            let first_update = region(212).exit;
                                                            match ir.model ensuring {
                                                                owns first_near: rb_at(tmp1);
                                                                owns parent->rb_left;
                                                                owns parent->rb_right;
                                                                owns iid->rb_left;
                                                                owns iid->rb_right;
                                                                owns zid->rb_left;
                                                                owns zid->rb_right;
                                                                fact first_near.model == rb_reparent(irm, zid);
                                                                fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                                fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid;
                                                                fact parent->rb_left == node;
                                                                fact parent->rb_right == iid;
                                                                fact iid->rb_right == zid;
                                                                fact zid->rb_left == tmp1;
                                                                fact zid->rb_right == at(inner_inputs, zid->rb_right);
                                                                fact iid->rb_left == at(inner_inputs, iid->rb_left);
                                                            } {
                                                                RbTree::Empty => {
                                                                    have irm == RbTree::Empty by { rewrite(irm, ir.model); close(); }
                                                                    unfold(ir);
                                                                    step(); step(); // Select and leave the null grandchild branch.
                                                                    let first_near = fold(rb_at(tmp1), { model: RbTree::Empty });
                                                                    have first_near.model == rb_reparent(irm, zid) by { rewrite(irm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, zid)); rewrite(rb_reparent(RbTree::Empty, zid), RbTree::Empty()); close(); }
                                                                },
                                                                RbTree::Node(cid, cp, cc, clm, crm) => {
                                                                    have irm == RbTree::Node(cid, cp, cc, clm, crm) by { rewrite(irm, ir.model); close(); }
                                                                    have rb_root_black(RbTree::Node(cid, cp, cc, clm, crm)) == 1 by { rewrite(RbTree::Node(cid, cp, cc, clm, crm), irm); close(); }
                                                                    apply(outer_black_node_color(cid, cp, cc, clm, crm));
                                                                    let { right: cr, left: cl } = unfold(ir);
                                                                    have tmp1 == cid;
                                                                    step(); // Enter the nonempty grandchild update.
                                                                    have separate(memory(parent->__rb_parent_color), memory(tmp1->__rb_parent_color));
                                                                    let parent_links_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(parent->rb_left) });
                                                                    let parent_links_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(parent->rb_right) });
                                                                    let inner_links_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(iid->rb_left) });
                                                                    let inner_links_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(iid->rb_right) });
                                                                    let sibling_links_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(zid->rb_left) });
                                                                    let sibling_links_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(zid->rb_right) });
                                                                    let unchanged_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                                    step(); // Store its new black parent word.
                                                                    unfold(unchanged_parent_tag);
                                                                    unfold(parent_links_left);
                                                                    unfold(parent_links_right);
                                                                    unfold(inner_links_left);
                                                                    unfold(inner_links_right);
                                                                    unfold(sibling_links_left);
                                                                    unfold(sibling_links_right);
                                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();

                                                                    have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                                    have cid->__rb_parent_color == (address(zid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == cid, sibling == zid); }
                                                                    have cid->__rb_parent_color == address(zid) + 1 by { apply(aligned_or_black_tag(zid)); rewrite(cid->__rb_parent_color, (address(zid) | 1)); close(); }
                                                                    have (cid->__rb_parent_color & 1) == 1 by {
                                                                        have (address(zid) & 7u64) == 0u64 by { close(); }
                                                                        apply(click::integer::uint64_mask_subset(address(zid), 7u64, 1u64));
                                                                        rewrite(cid->__rb_parent_color, (address(zid) | 1));
                                                                        apply(sets_low_parent_bit(address(zid)));
                                                                    }
                                                                    have cid->__rb_parent_color == address(zid) + (cid->__rb_parent_color & 1) by { close(); }
                                                                    have (cid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                                    let first_near = fold(rb_at(tmp1), { model: RbTree::Node(cid, zid, Color::Black, clm, crm), right: cr, left: cl });
                                                                    have first_near.model == rb_reparent(irm, zid) by { rewrite(irm, RbTree::Node(cid, cp, cc, clm, crm)); rewrite(cc, Color::Black); reveal(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), zid)); rewrite(rb_reparent(RbTree::Node(cid, cp, Color::Black, clm, crm), zid), RbTree::Node(cid, zid, Color::Black(), clm, crm)); close(); }
                                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                                    have parent->rb_left == node by { close(); }
                                                                    have parent->rb_right == iid by { close(); }
                                                                    have iid->rb_right == zid by { close(); }
                                                                    have zid->rb_left == tmp1 by { close(); }
                                                                    have zid->rb_right == at(inner_inputs, zid->rb_right) by { close(); }
                                                                    have iid->rb_left == at(inner_inputs, iid->rb_left) by { close(); }
                                                                },
                                                            }
                                                            let outer_sibling_right = fold(rb_saved_link(&zid->rb_right), { model: RbSavedLink::Link(at(inner_inputs, zid->rb_right)) });
                                                            let callback_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                            let callback_sibling_left = fold(rb_saved_link(&zid->rb_left), { model: RbSavedLink::Link(tmp1) });
                                                            let callback_new_sibling_link = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(zid) });
                                                            let callback_near_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(at(inner_inputs, iid->rb_left)) });
                                                            step(); // The augmentation callback preserves tree fields.
                                                            step(); step(); // Select the new sibling and far child for case 4.
                                                            have tmp1 == zid;
                                                            have sibling == iid;
                                                            have parent->rb_left == node by close();
                                                            have iid->rb_right == zid by close();
                                                            unfold(callback_near_left);
                                                            unfold(callback_new_sibling_link);
                                                            have zid->rb_right == at(inner_inputs, zid->rb_right) by close();
                                                            let outer_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });

                                                            let outer_near_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(zid) });
                                                            step(); // Read the near child.
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                            let outer_updated_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(tmp2) });
                                                            step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                            have sibling->rb_left == parent by deduce();
                                                            let outer_updated_sibling_link = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(parent) });
                                                            step(); // Blacken the far child.
                                                            unfold(outer_updated_sibling_link);
                                                            unfold(outer_updated_parent_right);
                                                            unfold(outer_parent_left);
                                                            unfold(outer_near_right);
                                                            unfold(callback_parent_tag);
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                                rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                            }
                                                            have zid->__rb_parent_color == (address(sibling) | 1) by close();
                                                            have zid->__rb_parent_color == (address(iid) | 1) by { deduce(zid->__rb_parent_color == (address(sibling) | 1), tmp1 == zid, sibling == iid); }
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by {
                                                                rewrite(parent->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                                rewrite(at(inner_inputs, parent->__rb_parent_color), address(sid) + color_bit(Color::Red));
                                                                close();
                                                            }
                                                            have parent->rb_left == node by close();
                                                            have parent->rb_right == tmp2 by close();
                                                            have iid->rb_left == parent by close();
                                                            have iid->rb_left == parent by { close(); }
                                                            have iid->rb_right == tmp1;
                                                            have iid->rb_right == zid by { close(); }
                                                            have id->rb_left == node by { deduce(parent->rb_left == node, parent == id); }
                                                            have aligned(iid, 8) by close();
                                                            have zid->__rb_parent_color == address(iid) + 1 by {
                                                                apply(aligned_or_black_tag(iid)); rewrite(zid->__rb_parent_color, (address(iid) | 1)); close();
                                                            }
                                                            have (zid->__rb_parent_color & 1) == 1 by {
                                                                have (address(iid) & 7u64) == 0u64 by { close(); }
                                                                apply(click::integer::uint64_mask_subset(address(iid), 7u64, 1u64));
                                                                rewrite(zid->__rb_parent_color, (address(iid) | 1));
                                                                apply(sets_low_parent_bit(address(iid)));
                                                            }
                                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by {
                                                                reveal(color_bit(Color::Black));
                                                                rewrite(color_bit(Color::Black), (1 as int32)); close();
                                                            }
                                                            have zid->__rb_parent_color == address(iid) + (zid->__rb_parent_color & 1) by {
                                                                rewrite((zid->__rb_parent_color & 1), 1); close();
                                                            }
                                                            have ((zid->__rb_parent_color & ~3) as (struct rb_node *)) == sibling by close();
                                                            let kept_far_tag = fold(rb_context_tag(zid, iid), { color: Color::Black });
                                                            match il.model ensuring {
                                                                owns near: rb_at(tmp2);
                                                                owns iid->rb_left;
                                                                owns iid->rb_right;
                                                                fact near.model == rb_reparent(ilm, parent);
                                                                fact parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color);
                                                                fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid;
                                                                fact parent->rb_left == node;
                                                                fact parent->rb_right == tmp2;
                                                                fact iid->rb_left == parent;
                                                                fact iid->rb_right == zid;
                                                            } {
                                                                RbTree::Empty => {
                                                                    have ilm == RbTree::Empty by { rewrite(ilm, il.model); close(); }
                                                                    unfold(il);
                                                                    have tmp2 == 0;
                                                                    step(); step(); // Select and complete the empty C arm.
                                                                    let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                                    have near.model == rb_reparent(ilm, parent) by { rewrite(ilm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                                },
                                                                RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                                    have ilm == RbTree::Node(nid, np, nc, nlm, nrm) by { rewrite(ilm, il.model); close(); }
                                                                    let { right: nr, left: nl } = unfold(il);
                                                                    have tmp2 == nid;
                                                                    have tmp2 != 0;
                                                                    have separate(memory(iid->rb_left), memory(tmp2->__rb_parent_color));
                                                                    have separate(memory(iid->rb_left), memory(tmp2->__rb_parent_color)) by close();
                                                                    have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                                    step(); // Select the nonempty near-child parent update.
                                                                    have separate(memory(parent->__rb_parent_color), memory(tmp2->__rb_parent_color));
                                                                    let near_call_left = fold(rb_saved_link(&iid->rb_left), { model: RbSavedLink::Link(parent) });
                                                                    let near_call_right = fold(rb_saved_link(&iid->rb_right), { model: RbSavedLink::Link(iid->rb_right) });
                                                                    let unchanged_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                                    step(rb_set_parent);
                                                                    unfold(unchanged_parent_tag);
                                                                    unfold(near_call_left);
                                                                    unfold(near_call_right);
                                                                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();

                                                                    have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                        deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                                    }
                                                                    have tmp2->__rb_parent_color == (color_bit(nc) | address(parent)) by { rewrite(tmp2->__rb_parent_color, ((at(statement(1).statement(1).statement(7).entry, tmp2->__rb_parent_color) & 1) | address(parent))); rewrite((at(statement(1).statement(1).statement(7).entry, tmp2->__rb_parent_color) & 1), color_bit(nc)); close(); }
                                                                    apply(aligned_parent_color_word(parent, nc));
                                                                    have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                        rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent))); close();
                                                                    }
                                                                    have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                        rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                        if color_bit(nc) == 0 { rewrite(color_bit(nc), 0); have aligned(parent, 2) by deduce(aligned(parent, 8)); close(); } else { apply(color_bit_nonzero_is_one(nc)); rewrite(color_bit(nc), 1); deduce(aligned(parent, 8)); }
                                                                    }
                                                                    have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1) by { rewrite((tmp2->__rb_parent_color & 1), color_bit(nc)); close(); }
                                                                    let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), right: nr, left: nl });
                                                                    have near.model == rb_reparent(ilm, parent) by { rewrite(ilm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                                    have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by { close(); }
                                                                    have id->rb_left == node;
                                                                    have parent->rb_left == node;
                                                                    have parent->rb_right == tmp2 by { close(); }
                                                                    have iid->rb_left == parent by close();
                                                                    have iid->rb_right == tmp1;
                                                                    have iid->rb_right == zid by { close(); }
                                                                },
                                                            }
                                                            unfold(kept_far_tag);
                                                            have parent->__rb_parent_color == at(inner_inputs, parent->__rb_parent_color) by close();
                                                            have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(parent->__rb_parent_color, at(inner_inputs, parent->__rb_parent_color)); close(); }
                                                            have red_up.model == Context::Left(sid, above, Color::Black, srm, um) by close();
                                                            apply(ctx_parent_word_from_color(red_up.model, sid, parent->__rb_parent_color, Color::Red));
                                                            have parent->rb_left == node by close();
                                                            have parent->rb_right == tmp2 by close();
                                                            have iid->rb_left == parent by close();
                                                            have iid->rb_right == zid by close();
                                                            have zid->__rb_parent_color == address(iid) + 1 by close();
                                                            have (zid->__rb_parent_color & 1) == 1 by close();
                                                            have zid->__rb_parent_color == address(iid) + (zid->__rb_parent_color & 1) by close();
                                                            have (zid->__rb_parent_color & 1) == color_bit(Color::Black) by close();
                                                            have ((zid->__rb_parent_color & ~3) as (struct rb_node *)) == sibling by close();
                                                            apply(rb_reparent_parent_is(irm, zid));
                                                            unfold(callback_sibling_left);
                                                            unfold(outer_sibling_right);
                                                            have zid->rb_left == at(first_update, tmp1) by close();
                                                            have zid->rb_right == at(inner_inputs, zid->rb_right) by close();
                                                            let far_tree = fold(rb_at(zid), { model: RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), right: rs, left: first_near });
                                                            apply(rb_parent_is_node_of(zid, iid, Color::Black, rb_reparent(irm, zid), zrm));
                                                            fold(rb_child_links(iid, parent, zid));
                                                            fold(rb_child_links(parent, node, tmp2));
                                                            let outer_rotation = statement(1).statement(1).statement(8).entry;
                                                            apply(ctx_node_is_identity(red_up.model, sid));
                                                            have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                            let { after: red_up } = step(__rb_rotate_set_parents, { c: red_up });
                                                            step(); // The augmentation callback preserves the tree resources.
                                                            unfold(rb_child_links(iid, parent, zid));
                                                            unfold(rb_child_links(parent, node, tmp2));
                                                            have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color);
                                                            have iid->__rb_parent_color == iid->__rb_parent_color by { close(); }
                                                            have iid->__rb_parent_color == at(outer_rotation, parent->__rb_parent_color) by close();
                                                            have iid->__rb_parent_color == address(sid) + color_bit(Color::Red) by { rewrite(iid->__rb_parent_color, at(outer_rotation, parent->__rb_parent_color)); close(); }
                                                            have (iid->__rb_parent_color & 1) == color_bit(Color::Red) by {
                                                                rewrite(iid->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                                apply(aligned_parent_color_bit(sid, Color::Red)); close();
                                                            }
                                                            have iid->__rb_parent_color == address(sid) + (iid->__rb_parent_color & 1) by { rewrite((iid->__rb_parent_color & 1), color_bit(Color::Red)); close(); }
                                                            have parent->__rb_parent_color == address(iid) + 1;
                                                            have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(iid) + 1); deduce(aligned(iid, 8)); }
                                                            have parent->__rb_parent_color == address(iid) + (parent->__rb_parent_color & 1) by { rewrite((parent->__rb_parent_color & 1), 1); close(); }
                                                            have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                            have iid->rb_left == parent by close();
                                                            have iid->rb_right == zid by close();
                                                            let rotated_up = fold(ctx_at(parent, root), { model: Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), sibling: far_tree, up: red_up });
                                                            have ctx_node_is(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), iid) == 1 by { reveal(ctx_node_is(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), iid)); rewrite(ctx_node_is(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), iid), ((if iid == iid { 1 } else { 0 }) as int32)); close(); }
                                                            apply(ctx_reroot_fixed(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), iid));
                                                            have near.model == rb_reparent(ilm, id) by { rewrite(id, parent); close(); }
                                                            apply(rb_reparent_parent_is(ilm, id));
                                                            have parent->rb_left == node by close();
                                                            have parent->rb_right == tmp2 by close();
                                                            let nc = fold(ctx_at(node, root), { model: Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um))), sibling: near, up: rotated_up });
                                                            have plug(nc.model, nt.model) == plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))) by { rewrite(nc.model, Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)))); reveal(plug(Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um))), nt.model)); rewrite(plug(Context::Left(id, iid, Color::Black, rb_reparent(ilm, id), Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um))), nt.model), plug(Context::Left(iid, sid, Color::Red(), RbTree::Node(zid, iid, Color::Black(), rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black(), srm, um)), RbTree::Node(id, iid, Color::Black(), nt.model, rb_reparent(ilm, id)))); reveal(plug(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)))); rewrite(plug(Context::Left(iid, sid, Color::Red, RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm), Context::Left(sid, above, Color::Black, srm, um)), RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id))), plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(iid, sid, Color::Red(), RbTree::Node(id, iid, Color::Black(), nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black(), rb_reparent(irm, zid), zrm)))); close(); }
                                                            have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm)))); close(); }
                                                            have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm)))); close(); }
                                                            have plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))) == erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), srm), um), nt.model) by {
                                                                apply(erase_flips_red_all_left_inner_red_result(id, above, sid, zid, iid, srm, zrm, ilm, irm, um, nt.model));
                                                            }
                                                            have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by {
                                                                rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))));
                                                                rewrite(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))), erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), srm), um), nt.model));
                                                                rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zlm);
                                                                rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close();
                                                            }
                                                            have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by {
                                                                rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm))));
                                                                rewrite(rb_inorder(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(iid, sid, Color::Red, RbTree::Node(id, iid, Color::Black, nt.model, rb_reparent(ilm, id)), RbTree::Node(zid, iid, Color::Black, rb_reparent(irm, zid), zrm)))), rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, RbTree::Node(iid, zid, Color::Red, ilm, irm), zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)));
                                                                rewrite(RbTree::Node(iid, zid, Color::Red, ilm, irm), zlm);
                                                                rewrite(rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model)));
                                                                rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close();
                                                            }
                                                            step(); // Break after both rotations with a balanced whole tree.
                                                        },
                                                    }

                                                }
                                            } else {
                                                unfold(red_deficit_tag);
                                                match zr.model {
                                                    RbTree::Empty => {
                                                        have zrm == RbTree::Empty by { rewrite(zrm, zr.model); close(); }
                                                        have rb_root_black(zrm) == 1 by { rewrite(zrm, RbTree::Empty); reveal(rb_root_black(RbTree::Empty)); rewrite(rb_root_black(RbTree::Empty), (1 as int32)); close(); }
                                                        close();
                                                    },
                                                    RbTree::Node(rid, rp, rc, rlm, rrm) => {
                                                        have zrm == RbTree::Node(rid, rp, rc, rlm, rrm) by { rewrite(zrm, zr.model); close(); }
                                                        have not(rb_root_black(RbTree::Node(rid, rp, rc, rlm, rrm)) == 1) by { rewrite(RbTree::Node(rid, rp, rc, rlm, rrm), zrm); close(); }
                                                        apply(outer_nonblack_node_color(rid, rp, rc, rlm, rrm));
                                                        have rb_parent_is(RbTree::Node(rid, rp, rc, rlm, rrm), zid) == 1 by { rewrite(RbTree::Node(rid, rp, rc, rlm, rrm), zrm); close(); }
                                                        apply(rb_parent_is_node_parent(rid, rp, rc, rlm, rrm, zid));
                                                        have zrm == RbTree::Node(rid, zid, Color::Red, rlm, rrm) by { rewrite(zrm, RbTree::Node(rid, rp, rc, rlm, rrm)); rewrite(rp, zid); rewrite(rc, Color::Red); close(); }
                                                        have ctx_rb(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), Context::Left(sid, above, Color::Black, srm, um)), Nat::Succ(black_height(nt.model)), Color::Black) == 1 by { rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm); close(); }
                                                        have rb_parent_consistent(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), Context::Left(sid, above, Color::Black, srm, um)), nt.model), 0) == 1 by { rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm); close(); }
                                                        apply(ctx_erase_case4_left_exit(sid, id, Color::Red, zid, rid, nt.model, zlm, rlm, rrm, Context::Left(sid, above, Color::Black, srm, um)));
                                                        let direct_inputs = statement(1).statement(1).statement(2).entry;
                                                        let { right: rr, left: rl } = unfold(zr);
                                                        have tmp1 == rid;
                                                        have sibling == zid;
                                                        have (rid->__rb_parent_color & 1) == 0 by { rewrite((rid->__rb_parent_color & 1), color_bit(Color::Red)); reveal(color_bit(Color::Red)); rewrite(color_bit(Color::Red), (0 as int32)); close(); }
                                                        have parent->__rb_parent_color == address(sid) + color_bit(Color::Red);
                                                        have parent->rb_left == node;
                                                        have sibling->rb_right == tmp1;
                                                        have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == sid by close();
                                                        have rid->rb_right == tmp1->rb_right by { rewrite(rid, tmp1); close(); }
                                                        have rid->rb_left == tmp1->rb_left by { rewrite(rid, tmp1); close(); }
                                                        let direct_far_right = fold(rb_saved_link(&rid->rb_right), { model: RbSavedLink::Link(rid->rb_right) });
                                                        let direct_far_left = fold(rb_saved_link(&rid->rb_left), { model: RbSavedLink::Link(rid->rb_left) });
                                                        let direct_parent_tag = fold(rb_context_tag(parent, sid), { color: Color::Red });
                                                        let direct_parent_left = fold(rb_saved_link(&parent->rb_left), { model: RbSavedLink::Link(node) });
                                                        let direct_sibling_right = fold(rb_saved_link(&at(direct_inputs, sibling)->rb_right), { model: RbSavedLink::Link(rid) });
                                                        step(); // Select the red far-child branch.
                                                        step(); // Leave the untaken cases-2/3 body.
                                                        step(); // Read the near child.
                                                        step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the near child to the parent.
                                                        let direct_parent_right = fold(rb_saved_link(&parent->rb_right), { model: RbSavedLink::Link(tmp2) });
                                                        step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); // Attach the parent under the sibling.
                                                        have sibling->rb_left == parent by deduce();
                                                        have at(direct_inputs, sibling) == sibling by close();
                                                        have at(direct_inputs, sibling)->rb_left == parent by { rewrite(at(direct_inputs, sibling), sibling); close(); }
                                                        let direct_sibling_left = fold(rb_saved_link(&at(direct_inputs, sibling)->rb_left), { model: RbSavedLink::Link(parent) });
                                                        step(); // Reparent and blacken the far child.
                                                        have tmp1->__rb_parent_color == (address(sibling) | 1) by close();
                                                        have rid->__rb_parent_color == (address(zid) | 1) by { deduce(tmp1->__rb_parent_color == (address(sibling) | 1), tmp1 == rid, sibling == zid); }
                                                        have aligned(zid, 8) by close();
                                                        apply(aligned_parent_word_from_bit(zid, 1));
                                                        have rid->__rb_parent_color == address(zid) + 1 by {
                                                            rewrite(rid->__rb_parent_color, (address(zid) | 1)); close();
                                                        }
                                                        have (rid->__rb_parent_color & 1) == 1 by {
                                                            have (address(zid) & 7u64) == 0u64 by { close(); }
                                                            apply(click::integer::uint64_mask_subset(address(zid), 7u64, 1u64));
                                                            rewrite(rid->__rb_parent_color, (address(zid) | 1));
                                                            apply(sets_low_parent_bit(address(zid)));
                                                        }
                                                        have (rid->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                        have rid->__rb_parent_color == address(zid) + (rid->__rb_parent_color & 1) by close();
                                                        have ((rid->__rb_parent_color & ~3) as (struct rb_node *)) == zid by close();
                                                        unfold(direct_far_right);
                                                        unfold(direct_far_left);
                                                        let far_tree = fold(rb_at(rid), { model: RbTree::Node(rid, zid, Color::Black, rlm, rrm), right: rr, left: rl });
                                                        match zl.model ensuring {
                                                            owns near: rb_at(tmp2);
                                                            fact near.model == rb_reparent(zlm, parent);
                                                        } {
                                                            RbTree::Empty => {
                                                                have zlm == RbTree::Empty;
                                                                unfold(zl);
                                                                have tmp2 == 0;
                                                                step(); step(); // Select and complete the empty C arm.
                                                                let near = fold(rb_at(tmp2), { model: RbTree::Empty });
                                                                have near.model == rb_reparent(zlm, parent) by { rewrite(zlm, RbTree::Empty); reveal(rb_reparent(RbTree::Empty, parent)); rewrite(rb_reparent(RbTree::Empty, parent), RbTree::Empty()); close(); }
                                                            },
                                                            RbTree::Node(nid, np, nc, nlm, nrm) => {
                                                                have zlm == RbTree::Node(nid, np, nc, nlm, nrm);
                                                                let { right: nr, left: nl } = unfold(zl);
                                                                have tmp2 == nid;
                                                                have tmp2 != 0;
                                                                have (tmp2->__rb_parent_color & 1) == color_bit(nc);
                                                                step(); // Select the nonempty near-child parent update.
                                                                step(rb_set_parent);
                                                                have ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                                                                    deduce(aligned(parent, 8), aligned(parent, 8) implies ((tmp2->__rb_parent_color & ~3) as (struct rb_node *)) == parent);
                                                                }
                                                                have tmp2->__rb_parent_color == (color_bit(nc) | address(parent));
                                                                have tmp2->__rb_parent_color == address(parent) + color_bit(nc) by {
                                                                    rewrite(tmp2->__rb_parent_color, (color_bit(nc) | address(parent)));
                                                                    apply(aligned_parent_color_word(parent, nc)); close();
                                                                }
                                                                have (tmp2->__rb_parent_color & 1) == color_bit(nc) by {
                                                                    rewrite(tmp2->__rb_parent_color, address(parent) + color_bit(nc));
                                                                    apply(aligned_parent_color_bit(parent, nc)); close();
                                                                }
                                                                have tmp2->__rb_parent_color == address(parent) + (tmp2->__rb_parent_color & 1);
                                                                let near = fold(rb_at(tmp2), { model: RbTree::Node(nid, parent, nc, nlm, nrm), right: nr, left: nl });
                                                                have near.model == rb_reparent(zlm, parent) by { rewrite(zlm, RbTree::Node(nid, np, nc, nlm, nrm)); reveal(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent)); rewrite(rb_reparent(RbTree::Node(nid, np, nc, nlm, nrm), parent), RbTree::Node(nid, parent, nc, nlm, nrm)); close(); }
                                                            },
                                                        }
                                                        unfold(direct_parent_tag);
                                                        unfold(direct_parent_left);
                                                        unfold(direct_parent_right);
                                                        unfold(direct_sibling_right);
                                                        unfold(direct_sibling_left);
                                                        have parent->__rb_parent_color == address(sid) + color_bit(Color::Red) by {
                                                            rewrite(parent->__rb_parent_color, address(sid) + (parent->__rb_parent_color & 1));
                                                            rewrite((parent->__rb_parent_color & 1), color_bit(Color::Red)); close();
                                                        }
                                                        have red_up.model == Context::Left(sid, above, Color::Black, srm, um) by close();
                                                        apply(ctx_parent_word_from_color(red_up.model, sid, parent->__rb_parent_color, Color::Red));
                                                        apply(rb_parent_is_node_of(rid, zid, Color::Black, rlm, rrm));
                                                        fold(rb_child_links(zid, parent, rid));
                                                        fold(rb_child_links(parent, node, tmp2));
                                                        apply(ctx_node_is_identity(red_up.model, sid));
                                                        let { after: red_up } = step(__rb_rotate_set_parents, { c: red_up });
                                                        step(); // The augmentation callback preserves the tree resources.
                                                        unfold(rb_child_links(zid, parent, rid));
                                                        unfold(rb_child_links(parent, node, tmp2));
                                                        have sibling->__rb_parent_color == at(statement(1).statement(1).statement(8).entry, parent->__rb_parent_color);
                                                        have at(direct_inputs, sibling)->__rb_parent_color == sibling->__rb_parent_color by { close(); }
                                                        have at(direct_inputs, sibling)->__rb_parent_color == at(statement(1).statement(1).statement(8).entry, parent->__rb_parent_color);
                                                        have at(direct_inputs, sibling)->__rb_parent_color == address(sid) + color_bit(Color::Red);
                                                        have (at(direct_inputs, sibling)->__rb_parent_color & 1) == color_bit(Color::Red) by {
                                                            rewrite(at(direct_inputs, sibling)->__rb_parent_color, address(sid) + color_bit(Color::Red));
                                                            apply(aligned_parent_color_bit(sid, Color::Red)); close();
                                                        }
                                                        have at(direct_inputs, sibling)->__rb_parent_color == address(sid) + (at(direct_inputs, sibling)->__rb_parent_color & 1);
                                                        have parent->__rb_parent_color == address(zid) + 1;
                                                        have (parent->__rb_parent_color & 1) == 1 by { rewrite(parent->__rb_parent_color, address(zid) + 1); deduce(aligned(zid, 8)); }
                                                        have parent->__rb_parent_color == address(zid) + (parent->__rb_parent_color & 1);
                                                        have (parent->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); rewrite(color_bit(Color::Black), (1 as int32)); close(); }
                                                        have at(direct_inputs, sibling)->rb_left == parent by close();
                                                        have at(direct_inputs, sibling)->rb_right == rid by close();
                                                        let rotated_up = fold(ctx_at(parent, root), { model: Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), sibling: far_tree, up: red_up });
                                                        have ctx_node_is(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), zid) == 1 by { reveal(ctx_node_is(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), zid)); rewrite(ctx_node_is(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), zid), ((if zid == zid { 1 } else { 0 }) as int32)); close(); }
                                                        apply(ctx_reroot_fixed(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), zid));
                                                        have near.model == rb_reparent(zlm, id) by { rewrite(id, parent); close(); }
                                                        apply(rb_reparent_parent_is(zlm, id));
                                                        have parent->rb_left == node by { close(); }
                                                        have parent->rb_right == tmp2 by { close(); }
                                                        let nc = fold(ctx_at(node, root), { model: Context::Left(id, zid, Color::Black, rb_reparent(zlm, id), Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um))), sibling: near, up: rotated_up });
                                                        have plug(nc.model, nt.model) == plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm))) by { rewrite(nc.model, Context::Left(id, zid, Color::Black, rb_reparent(zlm, id), Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)))); reveal(plug(Context::Left(id, zid, Color::Black, rb_reparent(zlm, id), Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um))), nt.model)); rewrite(plug(Context::Left(id, zid, Color::Black, rb_reparent(zlm, id), Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um))), nt.model), plug(Context::Left(zid, sid, Color::Red(), RbTree::Node(rid, zid, Color::Black(), rlm, rrm), Context::Left(sid, above, Color::Black(), srm, um)), RbTree::Node(id, zid, Color::Black(), nt.model, rb_reparent(zlm, id)))); reveal(plug(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)))); rewrite(plug(Context::Left(zid, sid, Color::Red, RbTree::Node(rid, zid, Color::Black, rlm, rrm), Context::Left(sid, above, Color::Black, srm, um)), RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id))), plug(Context::Left(sid, above, Color::Black(), srm, um), RbTree::Node(zid, sid, Color::Red(), RbTree::Node(id, zid, Color::Black(), nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black(), rlm, rrm)))); close(); }
                                                        have is_rb_root(plug(nc.model, nt.model)) == 1 by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm)))); close(); }
                                                        have rb_tree_parent_consistent(plug(nc.model, nt.model)) == 1 by { reveal(rb_tree_parent_consistent(plug(nc.model, nt.model))); rewrite(rb_tree_parent_consistent(plug(nc.model, nt.model)), (rb_parent_consistent(plug(nc.model, nt.model), 0) as int32)); rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm)))); close(); }
                                                        have rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm)) == 0 by { reveal(rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm))); rewrite(rb_root_black(RbTree::Node(rid, zid, Color::Red, rlm, rrm)), (0 as int32)); close(); }
                                                        have erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), srm), um), nt.model) == plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm))) by {
                                                            apply(erase_flips_red_all_left_outer_red_result(id, above, sid, zid, rid, srm, zlm, rlm, rrm, um, nt.model));
                                                        }
                                                        have plug(nc.model, nt.model) == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm)))); rewrite(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm))), erase_flips_red_all_result(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), srm), um), nt.model)); rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                        have rb_inorder(plug(nc.model, nt.model)) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(plug(nc.model, nt.model), plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm)))); rewrite(rb_inorder(plug(Context::Left(sid, above, Color::Black, srm, um), RbTree::Node(zid, sid, Color::Red, RbTree::Node(id, zid, Color::Black, nt.model, rb_reparent(zlm, id)), RbTree::Node(rid, zid, Color::Black, rlm, rrm)))), rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, RbTree::Node(rid, zid, Color::Red, rlm, rrm)), Context::Left(sid, above, Color::Black, srm, um)), nt.model))); rewrite(RbTree::Node(rid, zid, Color::Red, rlm, rrm), zrm); rewrite(rb_inorder(plug(Context::Left(id, sid, Color::Red, RbTree::Node(zid, id, Color::Black, zlm, zrm), Context::Left(sid, above, Color::Black, srm, um)), nt.model)), rb_inorder(plug(Context::Left(id, above, Color::Black, RbTree::Node(sid, id, Color::Red, RbTree::Node(zid, sid, Color::Black, zlm, zrm), srm), um), nt.model))); rewrite(RbTree::Node(zid, sid, Color::Black, zlm, zrm), slm); close(); }
                                                        step(); // Break with a balanced context around the unchanged focus.

                                                    },
                                                }
                                            }
                                        },
                                    }
                                },
                            }
                        },
                    }
                },
            }
        }
    }
    let after_loop = region(195).entry;
    let { whole: whole } = refold_to_root(node, root, { c: c, t: t });
    have whole.model == erase_flips_red_all_result(old(c.model), RbTree::Empty) by { rewrite(whole.model, at(after_loop, plug(c.model, t.model))); close(); }
    have is_rb_root(whole.model) == 1 by { rewrite(whole.model, at(after_loop, plug(c.model, t.model))); close(); }
    have rb_tree_parent_consistent(whole.model) == 1 by { rewrite(whole.model, at(after_loop, plug(c.model, t.model))); close(); }
    have rb_inorder(whole.model) == rb_inorder(plug(old(c.model), RbTree::Empty)) by { rewrite(whole.model, at(after_loop, plug(c.model, t.model))); close(); }
}
