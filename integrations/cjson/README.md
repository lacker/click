# cJSON v1.7.19

Click verifies `cJSON_IsNumber` from the unchanged upstream release using
GCC in the project's C89 mode and the compiler's native header search path.

- [Null input](cjson-is-number-null.click) returns zero.
- [Readable type field](cjson-is-number-tag.click) gives exactly the result
  of comparing the low eight bits of the tag with `cJSON_Number` (8).

It also verifies the static `parse_string` for these cases.

- [Missing opening quote](cjson-parse-string-nonquote.click) covers any
  in-bounds starting byte other than a double quote, including the last
  byte in the buffer. The next offset must fit in `ptrdiff_t`.
- [Unterminated string](cjson-parse-string-unterminated.click) covers an
  opening quote with no later quote byte in the buffer. The buffer length
  must fit in `ptrdiff_t`. The scan skips backslash pairs and fails either
  at the buffer end or on a trailing backslash. The proof handles the
  ordinary loop exit in `otherwise` with `finish()`, leaving the jump to
  `fail` for the proof after the loop.
  In both failure cases, the parser returns zero, sets the error offset to
  the starting offset plus one and preserves `item->type` and
  `item->valuestring`. Neither proof needs allocator hooks.
- [Empty string](cjson-parse-string-empty.click): when the input at `offset`
  is `""` and `parse_string` returns 1, `input_buffer->offset` has advanced by
  exactly 2. The proof runs the allocator callback through a named contract,
  carries `input_buffer->content` across the stores into the new string and
  the item, and relates the final `input_end - input_buffer->content` to the
  offset through the address laws. The allocator contract owns the returned
  bytes as initialized under its null guard. The proof only writes them.
- [Unescaped string](cjson-parse-string-unescaped.click) covers a quoted
  string with no interior quote or backslash in a buffer shorter than
  2,147,483,647 bytes. The allocator may fail or return uninitialized
  storage. The parser returns zero or one. On success it sets the string
  tag, advances just past the first closing quote and returns an allocation
  whose size equals the offset change. For an offset change of `n`, the
  first `n - 2` output bytes match the original input bytes immediately
  after the opening quote. The byte at index `n - 2` is NUL. On failure,
  the parser advances one byte and preserves the item's type and string
  pointer.
- [Simple escapes](cjson-parse-string-simple-escape.click) covers a single
  quoted escape in a four-byte input starting at offset zero. For each of
  `\b`, `\f`, `\n`, `\r`, `\t`, `\"`, `\\` and `\/`, success sets the string
  tag, advances to offset four and returns a three-byte allocation with
  the decoded byte followed by NUL. Failure advances to offset one and
  preserves the item's type and string pointer.
- [Prefixed simple escape](cjson-parse-string-prefixed-escape.click) checks
  a literal byte followed by any of the eight simple escapes at offset zero.
  It checks both output bytes, the terminator, the cursor and allocation failure.
- [Truncated Unicode escape](cjson-parse-string-unicode-truncated.click) checks
  a quoted `\u` followed by zero to three bytes other than quotes or backslashes
  at offset zero. Parsing fails at offset one, preserves the item and frees
  the buffer if allocation succeeded.
- [Unicode escape](cjson-parse-string-unicode.click) covers the quoted
  `\u0041` escape at offset zero. Success sets the string tag, advances to
  offset eight and returns a seven-byte allocation beginning with `A` and
  NUL. Allocation failure leaves the cursor at offset one.
- For a single quoted `\uXXXX` at offset zero, the four positions may
  contain any bytes except a quote or backslash. The
  [one-byte](cjson-parse-string-unicode-one-byte.click),
  [two-byte](cjson-parse-string-unicode-two-byte.click) and
  [three-byte](cjson-parse-string-unicode-three-byte.click) cases check the
  UTF-8 bytes, trailing NUL, string tag, allocation and final offset for
  non-surrogates. They use cJSON's own digit interpretation, which maps
  a group containing a non-hex digit to zero.
- A [surrogate pair](cjson-parse-string-unicode-pair.click) in a quoted
  `\uXXXX\uYYYY` at offset zero produces four UTF-8 bytes and NUL on
  success. The allocation has twelve bytes and the cursor advances to
  offset fourteen. Both groups have the same delimiter exclusions.
- A [lone surrogate](cjson-parse-string-unicode-lone-surrogate.click)
  or a [high surrogate followed by a second escape outside the low
  surrogate range](cjson-parse-string-unicode-invalid-pair.click) fails at
  offset one. Both cases preserve the item fields and release the output
  if it was allocated.
- [Unknown escape](cjson-parse-string-invalid-escape.click) covers the same
  input shape with any selector other than a simple escape or `u`. The
  parser returns zero at offset one and preserves both item fields. If
  allocation succeeds, the deallocation callback consumes the allocation
  and its three bytes, which may still be uninitialized.
- [Cleanup after a partial copy](cjson-parse-string-partial-cleanup.click)
  covers one literal byte followed by an unknown escape in a five-byte
  quoted input. The parser returns zero and preserves both item fields.
  The error offset is one or two. If allocation succeeds, the parser
  copies the literal byte and releases the entire four-byte allocation
  when it encounters the invalid escape.
- [Allocation failure](cjson-parse-string-allocation-failure.click) covers
  a quoted string of any length with no interior quote or backslash.
  When the allocator returns null, the parser returns zero, advances the
  input offset by one and preserves the item's type and string pointer.
- [Arbitrary input with a failing allocator](cjson-parse-string-scan-failure.click)
  starts at any in-bounds opening quote in a buffer whose length fits in
  `ptrdiff_t`. The remaining bytes are unrestricted. The scan can reach
  the buffer end, encounter a trailing backslash or find a closing quote
  and call the allocator. In all three cases the parser returns zero,
  advances one byte and preserves both item fields.

It also verifies the static `buffer_skip_whitespace`:

- [Skip whitespace](cjson-buffer-skip-whitespace.click): with readable
  `content[0..length]`, the result is `buffer`. When `offset < length` on entry,
  the new `offset` stays in `[old offset, length)`, every byte it skipped is at
  most 32, and it stops at a byte above 32 or at the last byte. Otherwise
  `offset` is unchanged. The loop proof keeps the skipped bytes below 33 across
  each `offset++` by preserving them over the store, and proves at the loop's
  false-guard exit, in `otherwise`, that `offset` reached `length` or stopped at
  a byte above 32. Each path through the final
  `if (buffer->offset == buffer->length) buffer->offset--;` is proved to the
  function exit on its own; the decrement path states the stored `uint64`
  value and converts it with `integer::uint64_subtract_to_integer`.

It also verifies the static `parse_hex4`:

- [Four hex digits](cjson-parse-hex4.click): with readable `input[0..4]`, when
  all four bytes are hex digits (`0`-`9`, `A`-`F`, `a`-`f`) the result is their
  big-endian value, `4096 * d0 + 256 * d1 + 16 * d2 + d3`; otherwise it is 0.
  The loop invariant is one disjunct per pass count, giving the partial value
  of the digits read so far. Each pass is proved per digit class and per pass
  count: the class's theorem gives the digit's value, and the `h << 4` is
  related to multiplication by 16 from the exact result's range. A byte in no
  class is split at the boundaries the C tests (`< 48`, `< 65`, `< 97`) so each
  test has one truth value, and its `return 0` proves the postconditions from
  `not is_hex` of that byte.

It also verifies the static `utf16_literal_to_utf8`, which converts a `\uXXXX`
escape, or a surrogate pair of them, to UTF-8:

- [Truncated escape](cjson-utf16-short.click) proves that zero to five
  remaining bytes in the same allocation give a zero return and leave
  the output pointer unchanged. The caller needs no writable output bytes.
- [UTF-16 escape](cjson-utf16-literal-to-utf8.click): the input
  `input_pointer[0..input_end - input_pointer]` is readable and at least six
  bytes long, and `*output_pointer` has four writable bytes that may be
  uninitialized. Let `v` be the
  value of the four hex digits at bytes 2-5, or 0 if any is not a hex digit.
  - A low surrogate (`0xDC00`-`0xDFFF`) returns 0.
  - Any other non-surrogate returns 6. It writes the 1-, 2- or 3-byte UTF-8
    encoding of `v` and advances `*output_pointer` by that length.
  - A high surrogate (`0xD800`-`0xDBFF`) returns 0 unless at least twelve bytes
    are readable and bytes 6-11 are `\u` followed by a low surrogate `w`. In
    that case it returns 12, writes the 4-byte encoding of
    `0x10000 + 1024 * (v - 0xD800) + (w - 0xDC00)`, and advances
    `*output_pointer` by 4.

  The sidecar imports [the `parse_hex4` sidecar](cjson-parse-hex4.click) for
  `is_hex`, `hex_value` and the `parse_hex4` contract.

The proofs share a compiler import rooted at `cJSON_IsNumber`,
`parse_string`, `buffer_skip_whitespace`, `parse_hex4`, and
`utf16_literal_to_utf8`. The script
extracts the pinned commit, runs the upstream CMake build, and constructs a
Click project from the C89, visibility, code-generation, and macro switches
used here. It supplies GCC's system include directories in their native order.

```sh
git clone --branch v1.7.19 --single-branch https://github.com/DaveGamble/cJSON.git
integrations/cjson/verify.sh cJSON
```

Use x86-64 Linux with GCC at `/usr/bin/gcc`, CMake, Python 3, and Click.
Set `CLICK` to select a specific Click binary. The [pinned source][release]
is commit `c859b25da02955fef659d658b8f324b5cde87be3`.

[release]: https://github.com/DaveGamble/cJSON/tree/c859b25da02955fef659d658b8f324b5cde87be3
