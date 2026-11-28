module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram74_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_31_gram96_run0 : Option (Grid 12) := box19941_31_gram96_run0Rows.map Grid.ofRows
private theorem box19941_31_gram96_run0_eq : (box19941_31_gram74_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_31_gram96_run0 := by decide +kernel

private theorem box19941_31_gram96_run : box19941_31_gram74_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_31_gram96_run0 :=
  box19941_31_gram96_run0_eq

private def box19941_31_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram96_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram96_left : Option (Grid 12) := box19941_31_gram96_leftRows.map Grid.ofRows
private theorem box19941_31_gram96_left_eq : splitChild? row19941Orientation.signs box19941_31_gram96_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram96_left := by decide +kernel

private def box19941_31_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram96_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram96_right : Option (Grid 12) := box19941_31_gram96_rightRows.map Grid.ofRows
private theorem box19941_31_gram96_right_eq : splitChild? row19941Orientation.signs box19941_31_gram96_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram96_right := by decide +kernel

private def box19941_31_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram96_left.bind (run row19941Orientation.signs 18 0x536253212130321021535362213032102153536265322130321063b8215353b1b671b731))).map Grid.toRows)
private def box19941_31_gram97_run0 : Option (Grid 12) := box19941_31_gram97_run0Rows.map Grid.ofRows
private theorem box19941_31_gram97_run0_eq : (box19941_31_gram96_left.bind (run row19941Orientation.signs 18 0x536253212130321021535362213032102153536265322130321063b8215353b1b671b731)) = box19941_31_gram97_run0 := by decide +kernel

private theorem box19941_31_gram97_run : box19941_31_gram96_left.bind (run row19941Orientation.signs 18 0x536253212130321021535362213032102153536265322130321063b8215353b1b671b731) = box19941_31_gram97_run0 :=
  box19941_31_gram97_run0_eq

def box19941_31_gram97 : Tree 12 := .close 18 0x536253212130321021535362213032102153536265322130321063b8215353b1b671b731
private theorem box19941_31_gram97_checked : box19941_31_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram97_run (by decide +kernel)

private def box19941_31_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram96_right.bind (run row19941Orientation.signs 11 0x65716120605250b1708165718173b073708187b381b3))).map Grid.toRows)
private def box19941_31_gram98_run0 : Option (Grid 12) := box19941_31_gram98_run0Rows.map Grid.ofRows
private theorem box19941_31_gram98_run0_eq : (box19941_31_gram96_right.bind (run row19941Orientation.signs 11 0x65716120605250b1708165718173b073708187b381b3)) = box19941_31_gram98_run0 := by decide +kernel

private theorem box19941_31_gram98_run : box19941_31_gram96_right.bind (run row19941Orientation.signs 11 0x65716120605250b1708165718173b073708187b381b3) = box19941_31_gram98_run0 :=
  box19941_31_gram98_run0_eq

private def box19941_31_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram98_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram98_left : Option (Grid 12) := box19941_31_gram98_leftRows.map Grid.ofRows
private theorem box19941_31_gram98_left_eq : splitChild? row19941Orientation.signs box19941_31_gram98_run0 0 0 4 11 (41630651223080) false = box19941_31_gram98_left := by decide +kernel

private def box19941_31_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram98_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram98_right : Option (Grid 12) := box19941_31_gram98_rightRows.map Grid.ofRows
private theorem box19941_31_gram98_right_eq : splitChild? row19941Orientation.signs box19941_31_gram98_run0 0 0 4 11 (41630651223080) true = box19941_31_gram98_right := by decide +kernel

private def box19941_31_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram98_left.bind (run row19941Orientation.signs 23 0x21536052b6526532a051503184b0632043baa8b3a1b3b7a3a3415341403143baa2b5a9b4a5b4a3b4a1b454b143b1))).map Grid.toRows)
private def box19941_31_gram99_run0 : Option (Grid 12) := box19941_31_gram99_run0Rows.map Grid.ofRows
private theorem box19941_31_gram99_run0_eq : (box19941_31_gram98_left.bind (run row19941Orientation.signs 23 0x21536052b6526532a051503184b0632043baa8b3a1b3b7a3a3415341403143baa2b5a9b4a5b4a3b4a1b454b143b1)) = box19941_31_gram99_run0 := by decide +kernel

private theorem box19941_31_gram99_run : box19941_31_gram98_left.bind (run row19941Orientation.signs 23 0x21536052b6526532a051503184b0632043baa8b3a1b3b7a3a3415341403143baa2b5a9b4a5b4a3b4a1b454b143b1) = box19941_31_gram99_run0 :=
  box19941_31_gram99_run0_eq

private def box19941_31_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram99_run0 0 0 1 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram99_left : Option (Grid 12) := box19941_31_gram99_leftRows.map Grid.ofRows
private theorem box19941_31_gram99_left_eq : splitChild? row19941Orientation.signs box19941_31_gram99_run0 0 0 1 11 (69642018960806) false = box19941_31_gram99_left := by decide +kernel

private def box19941_31_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram99_run0 0 0 1 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram99_right : Option (Grid 12) := box19941_31_gram99_rightRows.map Grid.ofRows
private theorem box19941_31_gram99_right_eq : splitChild? row19941Orientation.signs box19941_31_gram99_run0 0 0 1 11 (69642018960806) true = box19941_31_gram99_right := by decide +kernel

private def box19941_31_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram99_left.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120321043ba60b4a8b3a1b3b7a380a32153b671a3415341403164b0213061203210a5b460b42153a043b6526052653254b143b1b671b251b0512130632061203210))).map Grid.toRows)
private def box19941_31_gram100_run0 : Option (Grid 12) := box19941_31_gram100_run0Rows.map Grid.ofRows
private theorem box19941_31_gram100_run0_eq : (box19941_31_gram99_left.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120321043ba60b4a8b3a1b3b7a380a32153b671a3415341403164b0213061203210a5b460b42153a043b6526052653254b143b1b671b251b0512130632061203210)) = box19941_31_gram100_run0 := by decide +kernel

private def box19941_31_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram100_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120))).map Grid.toRows)
private def box19941_31_gram100_run32 : Option (Grid 12) := box19941_31_gram100_run32Rows.map Grid.ofRows
private theorem box19941_31_gram100_run32_eq : (box19941_31_gram100_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120)) = box19941_31_gram100_run32 := by decide +kernel

private def box19941_31_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram100_run32.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051))).map Grid.toRows)
private def box19941_31_gram100_run64 : Option (Grid 12) := box19941_31_gram100_run64Rows.map Grid.ofRows
private theorem box19941_31_gram100_run64_eq : (box19941_31_gram100_run32.bind (run row19941Orientation.signs 32 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051)) = box19941_31_gram100_run64 := by decide +kernel

private def box19941_31_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram100_run64.bind (run row19941Orientation.signs 31 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210))).map Grid.toRows)
private def box19941_31_gram100_run96 : Option (Grid 12) := box19941_31_gram100_run96Rows.map Grid.ofRows
private theorem box19941_31_gram100_run96_eq : (box19941_31_gram100_run64.bind (run row19941Orientation.signs 31 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210)) = box19941_31_gram100_run96 := by decide +kernel

private theorem box19941_31_gram100_run : box19941_31_gram99_left.bind (run row19941Orientation.signs 127 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120321043ba60b4a8b3a1b3b7a380a32153b671a3415341403164b0213061203210a5b460b42153a043b6526052653254b143b1b671b251b0512130632061203210) = box19941_31_gram100_run96 :=
  run_from_eq row19941Orientation.signs 32 95 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120321043ba60b4a8b3a1b3b7a380a32153b671a3415341403164b0213061203210a5b460b42153a043b6526052653254b143b1b671b251b0512130632061203210 box19941_31_gram100_run0_eq (run_from_eq row19941Orientation.signs 32 63 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120 box19941_31_gram100_run32_eq (run_from_eq row19941Orientation.signs 32 31 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051 box19941_31_gram100_run64_eq (box19941_31_gram100_run96_eq)))

def box19941_31_gram100 : Tree 12 := .close 127 0x809480a39062605292b184b0b980b940213065203210b26560b491849084a0b3b0a380a3215390625062b6526052b251b05184b064b0b680213065203210928660b48694a0b382a3b0a380a3a253215350626052b671b051904184b064b0213065206120321060b49184a0b380a321535062b6526052a0b1b671b251b051213065206120321060b42153506260526532b671503184b064b0213063206120321060b4b65260526532a5b1b671b251b051a051534150314031213063206120321043ba60b4a8b3a1b3b7a380a32153b671a3415341403164b0213061203210a5b460b42153a043b6526052653254b143b1b671b251b0512130632061203210
private theorem box19941_31_gram100_checked : box19941_31_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram100_run (by decide +kernel)

private def box19941_31_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram99_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b04190415041a031403184b064b0321043baa5b4a1b49184a8b384b3a1b381b387a3b0a380a32153a0436052653254b1a3b143b1b671b341b731b0312130632061203210))).map Grid.toRows)
private def box19941_31_gram101_run0 : Option (Grid 12) := box19941_31_gram101_run0Rows.map Grid.ofRows
private theorem box19941_31_gram101_run0_eq : (box19941_31_gram99_right.bind (run row19941Orientation.signs 32 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b04190415041a031403184b064b0321043baa5b4a1b49184a8b384b3a1b381b387a3b0a380a32153a0436052653254b1a3b143b1b671b341b731b0312130632061203210)) = box19941_31_gram101_run0 := by decide +kernel

private def box19941_31_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram101_run0.bind (run row19941Orientation.signs 20 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b0419041))).map Grid.toRows)
private def box19941_31_gram101_run32 : Option (Grid 12) := box19941_31_gram101_run32Rows.map Grid.ofRows
private theorem box19941_31_gram101_run32_eq : (box19941_31_gram101_run0.bind (run row19941Orientation.signs 20 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b0419041)) = box19941_31_gram101_run32 := by decide +kernel

private theorem box19941_31_gram101_run : box19941_31_gram99_right.bind (run row19941Orientation.signs 52 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b04190415041a031403184b064b0321043baa5b4a1b49184a8b384b3a1b381b387a3b0a380a32153a0436052653254b1a3b143b1b671b341b731b0312130632061203210) = box19941_31_gram101_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b04190415041a031403184b064b0321043baa5b4a1b49184a8b384b3a1b381b387a3b0a380a32153a0436052653254b1a3b143b1b671b341b731b0312130632061203210 box19941_31_gram101_run0_eq (box19941_31_gram101_run32_eq)

def box19941_31_gram101 : Tree 12 := .close 52 0x8094906292a0a9409286907660b48694908470b382a3a253a0436052a5b19781a3415341b04190415041a031403184b064b0321043baa5b4a1b49184a8b384b3a1b381b387a3b0a380a32153a0436052653254b1a3b143b1b671b341b731b0312130632061203210
private theorem box19941_31_gram101_checked : box19941_31_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram101_run (by decide +kernel)

def box19941_31_gram99 : Tree 12 := .split 23 0x21536052b6526532a051503184b0632043baa8b3a1b3b7a3a3415341403143baa2b5a9b4a5b4a3b4a1b454b143b1 1 11 (69642018960806) box19941_31_gram100 box19941_31_gram101
private theorem box19941_31_gram99_checked : box19941_31_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram99_run box19941_31_gram99_left_eq box19941_31_gram99_right_eq box19941_31_gram100_checked box19941_31_gram101_checked

private def box19941_31_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram98_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4))).map Grid.toRows)
private def box19941_31_gram102_run0 : Option (Grid 12) := box19941_31_gram102_run0Rows.map Grid.ofRows
private theorem box19941_31_gram102_run0_eq : (box19941_31_gram98_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4)) = box19941_31_gram102_run0 := by decide +kernel

private theorem box19941_31_gram102_run : box19941_31_gram98_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4) = box19941_31_gram102_run0 :=
  box19941_31_gram102_run0_eq

private def box19941_31_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram102_run0 0 0 1 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram102_left : Option (Grid 12) := box19941_31_gram102_leftRows.map Grid.ofRows
private theorem box19941_31_gram102_left_eq : splitChild? row19941Orientation.signs box19941_31_gram102_run0 0 0 1 11 (69642018960806) false = box19941_31_gram102_left := by decide +kernel

private def box19941_31_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram102_run0 0 0 1 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram102_right : Option (Grid 12) := box19941_31_gram102_rightRows.map Grid.ofRows
private theorem box19941_31_gram102_right_eq : splitChild? row19941Orientation.signs box19941_31_gram102_run0 0 0 1 11 (69642018960806) true = box19941_31_gram102_right := by decide +kernel

private def box19941_31_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram102_left.bind (run row19941Orientation.signs 15 0x60b4a051a5b150b140b1b671534143baa1b4b073b652605254b150b1b731))).map Grid.toRows)
private def box19941_31_gram103_run0 : Option (Grid 12) := box19941_31_gram103_run0Rows.map Grid.ofRows
private theorem box19941_31_gram103_run0_eq : (box19941_31_gram102_left.bind (run row19941Orientation.signs 15 0x60b4a051a5b150b140b1b671534143baa1b4b073b652605254b150b1b731)) = box19941_31_gram103_run0 := by decide +kernel

private theorem box19941_31_gram103_run : box19941_31_gram102_left.bind (run row19941Orientation.signs 15 0x60b4a051a5b150b140b1b671534143baa1b4b073b652605254b150b1b731) = box19941_31_gram103_run0 :=
  box19941_31_gram103_run0_eq

private def box19941_31_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram103_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram103_left : Option (Grid 12) := box19941_31_gram103_leftRows.map Grid.ofRows
private theorem box19941_31_gram103_left_eq : splitChild? row19941Orientation.signs box19941_31_gram103_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram103_left := by decide +kernel

private def box19941_31_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram103_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram103_right : Option (Grid 12) := box19941_31_gram103_rightRows.map Grid.ofRows
private theorem box19941_31_gram103_right_eq : splitChild? row19941Orientation.signs box19941_31_gram103_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram103_right := by decide +kernel

private def box19941_31_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram103_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183817321536052653264b150b140b1b671534184b0213063206120321043baa0b460b4a8b387b381b370b3b0732153b652a3b153b170b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_31_gram104_run0 : Option (Grid 12) := box19941_31_gram104_run0Rows.map Grid.ofRows
private theorem box19941_31_gram104_run0_eq : (box19941_31_gram103_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183817321536052653264b150b140b1b671534184b0213063206120321043baa0b460b4a8b387b381b370b3b0732153b652a3b153b170b1b671b251b731b0316120)) = box19941_31_gram104_run0 := by decide +kernel

private def box19941_31_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram104_run0.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183))).map Grid.toRows)
private def box19941_31_gram104_run32 : Option (Grid 12) := box19941_31_gram104_run32Rows.map Grid.ofRows
private theorem box19941_31_gram104_run32_eq : (box19941_31_gram104_run0.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183)) = box19941_31_gram104_run32 := by decide +kernel

private def box19941_31_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram104_run32.bind (run row19941Orientation.signs 29 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b1))).map Grid.toRows)
private def box19941_31_gram104_run64 : Option (Grid 12) := box19941_31_gram104_run64Rows.map Grid.ofRows
private theorem box19941_31_gram104_run64_eq : (box19941_31_gram104_run32.bind (run row19941Orientation.signs 29 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b1)) = box19941_31_gram104_run64 := by decide +kernel

private theorem box19941_31_gram104_run : box19941_31_gram103_left.bind (run row19941Orientation.signs 93 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183817321536052653264b150b140b1b671534184b0213063206120321043baa0b460b4a8b387b381b370b3b0732153b652a3b153b170b1b671b251b731b0316120) = box19941_31_gram104_run64 :=
  run_from_eq row19941Orientation.signs 32 61 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183817321536052653264b150b140b1b671534184b0213063206120321043baa0b460b4a8b387b381b370b3b0732153b652a3b153b170b1b671b251b731b0316120 box19941_31_gram104_run0_eq (run_from_eq row19941Orientation.signs 32 29 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183 box19941_31_gram104_run32_eq (box19941_31_gram104_run64_eq))

def box19941_31_gram104 : Tree 12 := .close 93 0x81308094906292b1b251b980b94021303210b26560b421539062653263b192b1b671b251b980213061203210b26560b4918421539062653263b192b1b671b25184b0b9402130612032109076b26560b49184908480a32153b65265329781b671b251a051904184b02130632061203210a0b460b4918480a37183817321536052653264b150b140b1b671534184b0213063206120321043baa0b460b4a8b387b381b370b3b0732153b652a3b153b170b1b671b251b731b0316120
private theorem box19941_31_gram104_checked : box19941_31_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram104_run (by decide +kernel)

private def box19941_31_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram103_right.bind (run row19941Orientation.signs 17 0x6052654060b460526532b671635164b061b0b6526052653250b140b1b251b0316320))).map Grid.toRows)
private def box19941_31_gram105_run0 : Option (Grid 12) := box19941_31_gram105_run0Rows.map Grid.ofRows
private theorem box19941_31_gram105_run0_eq : (box19941_31_gram103_right.bind (run row19941Orientation.signs 17 0x6052654060b460526532b671635164b061b0b6526052653250b140b1b251b0316320)) = box19941_31_gram105_run0 := by decide +kernel

private theorem box19941_31_gram105_run : box19941_31_gram103_right.bind (run row19941Orientation.signs 17 0x6052654060b460526532b671635164b061b0b6526052653250b140b1b251b0316320) = box19941_31_gram105_run0 :=
  box19941_31_gram105_run0_eq

def box19941_31_gram105 : Tree 12 := .close 17 0x6052654060b460526532b671635164b061b0b6526052653250b140b1b251b0316320
private theorem box19941_31_gram105_checked : box19941_31_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram105_run (by decide +kernel)

def box19941_31_gram103 : Tree 12 := .split 15 0x60b4a051a5b150b140b1b671534143baa1b4b073b652605254b150b1b731 3 11 (-125664754436261) box19941_31_gram104 box19941_31_gram105
private theorem box19941_31_gram103_checked : box19941_31_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram103_run box19941_31_gram103_left_eq box19941_31_gram103_right_eq box19941_31_gram104_checked box19941_31_gram105_checked

private def box19941_31_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram102_right.bind (run row19941Orientation.signs 9 0xa051a5b4a1b470b3b073b65254b1b731b031))).map Grid.toRows)
private def box19941_31_gram106_run0 : Option (Grid 12) := box19941_31_gram106_run0Rows.map Grid.ofRows
private theorem box19941_31_gram106_run0_eq : (box19941_31_gram102_right.bind (run row19941Orientation.signs 9 0xa051a5b4a1b470b3b073b65254b1b731b031)) = box19941_31_gram106_run0 := by decide +kernel

private theorem box19941_31_gram106_run : box19941_31_gram102_right.bind (run row19941Orientation.signs 9 0xa051a5b4a1b470b3b073b65254b1b731b031) = box19941_31_gram106_run0 :=
  box19941_31_gram106_run0_eq

private def box19941_31_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram106_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram106_left : Option (Grid 12) := box19941_31_gram106_leftRows.map Grid.ofRows
private theorem box19941_31_gram106_left_eq : splitChild? row19941Orientation.signs box19941_31_gram106_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram106_left := by decide +kernel

private def box19941_31_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram106_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram106_right : Option (Grid 12) := box19941_31_gram106_rightRows.map Grid.ofRows
private theorem box19941_31_gram106_right_eq : splitChild? row19941Orientation.signs box19941_31_gram106_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram106_right := by decide +kernel

private def box19941_31_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram106_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b6526052653263b150b19781b671b251a34153417531403184b064b021306120321043ba60b487b381b371b3a0b370b3b0732153a3b153b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram107_run0 : Option (Grid 12) := box19941_31_gram107_run0Rows.map Grid.ofRows
private theorem box19941_31_gram107_run0_eq : (box19941_31_gram106_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b6526052653263b150b19781b671b251a34153417531403184b064b021306120321043ba60b487b381b371b3a0b370b3b0732153a3b153b143b140b1b671b731b031)) = box19941_31_gram107_run0 := by decide +kernel

private def box19941_31_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram107_run0.bind (run row19941Orientation.signs 24 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b652))).map Grid.toRows)
private def box19941_31_gram107_run32 : Option (Grid 12) := box19941_31_gram107_run32Rows.map Grid.ofRows
private theorem box19941_31_gram107_run32_eq : (box19941_31_gram107_run0.bind (run row19941Orientation.signs 24 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b652)) = box19941_31_gram107_run32 := by decide +kernel

private theorem box19941_31_gram107_run : box19941_31_gram106_left.bind (run row19941Orientation.signs 56 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b6526052653263b150b19781b671b251a34153417531403184b064b021306120321043ba60b487b381b371b3a0b370b3b0732153a3b153b143b140b1b671b731b031) = box19941_31_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b6526052653263b150b19781b671b251a34153417531403184b064b021306120321043ba60b487b381b371b3a0b370b3b0732153a3b153b143b140b1b671b731b031 box19941_31_gram107_run0_eq (box19941_31_gram107_run32_eq)

def box19941_31_gram107 : Tree 12 := .close 56 0x809480a39062927197617261a051403184b021306120321043ba61b460b49184a8b3718381738073725321535362b6526052653263b150b19781b671b251a34153417531403184b064b021306120321043ba60b487b381b371b3a0b370b3b0732153a3b153b143b140b1b671b731b031
private theorem box19941_31_gram107_checked : box19941_31_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram107_run (by decide +kernel)

private def box19941_31_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram106_right.bind (run row19941Orientation.signs 32 0x97819041b6a7907660b4918480a3817321539781b671a05184b064b0a63063206120a0b460b4918480a371836052653250b1b6715341403184b0632043baa8b387b381b3a0b3b073a3b143b1))).map Grid.toRows)
private def box19941_31_gram108_run0 : Option (Grid 12) := box19941_31_gram108_run0Rows.map Grid.ofRows
private theorem box19941_31_gram108_run0_eq : (box19941_31_gram106_right.bind (run row19941Orientation.signs 32 0x97819041b6a7907660b4918480a3817321539781b671a05184b064b0a63063206120a0b460b4918480a371836052653250b1b6715341403184b0632043baa8b387b381b3a0b3b073a3b143b1)) = box19941_31_gram108_run0 := by decide +kernel

private def box19941_31_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram108_run0.bind (run row19941Orientation.signs 6 0x97819041b6a7907660b49184))).map Grid.toRows)
private def box19941_31_gram108_run32 : Option (Grid 12) := box19941_31_gram108_run32Rows.map Grid.ofRows
private theorem box19941_31_gram108_run32_eq : (box19941_31_gram108_run0.bind (run row19941Orientation.signs 6 0x97819041b6a7907660b49184)) = box19941_31_gram108_run32 := by decide +kernel

private theorem box19941_31_gram108_run : box19941_31_gram106_right.bind (run row19941Orientation.signs 38 0x97819041b6a7907660b4918480a3817321539781b671a05184b064b0a63063206120a0b460b4918480a371836052653250b1b6715341403184b0632043baa8b387b381b3a0b3b073a3b143b1) = box19941_31_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x97819041b6a7907660b4918480a3817321539781b671a05184b064b0a63063206120a0b460b4918480a371836052653250b1b6715341403184b0632043baa8b387b381b3a0b3b073a3b143b1 box19941_31_gram108_run0_eq (box19941_31_gram108_run32_eq)

private def box19941_31_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram108_run32 0 0 4 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram108_left : Option (Grid 12) := box19941_31_gram108_leftRows.map Grid.ofRows
private theorem box19941_31_gram108_left_eq : splitChild? row19941Orientation.signs box19941_31_gram108_run32 0 0 4 11 (47232924770625) false = box19941_31_gram108_left := by decide +kernel

private def box19941_31_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram108_run32 0 0 4 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram108_right : Option (Grid 12) := box19941_31_gram108_rightRows.map Grid.ofRows
private theorem box19941_31_gram108_right_eq : splitChild? row19941Orientation.signs box19941_31_gram108_run32 0 0 4 11 (47232924770625) true = box19941_31_gram108_right := by decide +kernel

private def box19941_31_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram108_left.bind (run row19941Orientation.signs 32 0x809490626052503184b092a080a3a2539062605292b1a051a341534150414031b980b9402130321043ba9076b265a9b4a5b4a3b4a1b460b491849084653254b143b1b25184b0))).map Grid.toRows)
private def box19941_31_gram109_run0 : Option (Grid 12) := box19941_31_gram109_run0Rows.map Grid.ofRows
private theorem box19941_31_gram109_run0_eq : (box19941_31_gram108_left.bind (run row19941Orientation.signs 32 0x809490626052503184b092a080a3a2539062605292b1a051a341534150414031b980b9402130321043ba9076b265a9b4a5b4a3b4a1b460b491849084653254b143b1b25184b0)) = box19941_31_gram109_run0 := by decide +kernel

private def box19941_31_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram109_run0.bind (run row19941Orientation.signs 3 0x809490626052))).map Grid.toRows)
private def box19941_31_gram109_run32 : Option (Grid 12) := box19941_31_gram109_run32Rows.map Grid.ofRows
private theorem box19941_31_gram109_run32_eq : (box19941_31_gram109_run0.bind (run row19941Orientation.signs 3 0x809490626052)) = box19941_31_gram109_run32 := by decide +kernel

private theorem box19941_31_gram109_run : box19941_31_gram108_left.bind (run row19941Orientation.signs 35 0x809490626052503184b092a080a3a2539062605292b1a051a341534150414031b980b9402130321043ba9076b265a9b4a5b4a3b4a1b460b491849084653254b143b1b25184b0) = box19941_31_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x809490626052503184b092a080a3a2539062605292b1a051a341534150414031b980b9402130321043ba9076b265a9b4a5b4a3b4a1b460b491849084653254b143b1b25184b0 box19941_31_gram109_run0_eq (box19941_31_gram109_run32_eq)

def box19941_31_gram109 : Tree 12 := .close 35 0x809490626052503184b092a080a3a2539062605292b1a051a341534150414031b980b9402130321043ba9076b265a9b4a5b4a3b4a1b460b491849084653254b143b1b25184b0
private theorem box19941_31_gram109_checked : box19941_31_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram109_run (by decide +kernel)

private def box19941_31_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram108_right.bind (run row19941Orientation.signs 32 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a2539062a3b192b1b671b251a051534184b0b98021306120321043ba9076b265a9b4a5b4a1b460b4918490842153653254b140b1b67184b0b9402130632061203210))).map Grid.toRows)
private def box19941_31_gram110_run0 : Option (Grid 12) := box19941_31_gram110_run0Rows.map Grid.ofRows
private theorem box19941_31_gram110_run0_eq : (box19941_31_gram108_right.bind (run row19941Orientation.signs 32 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a2539062a3b192b1b671b251a051534184b0b98021306120321043ba9076b265a9b4a5b4a1b460b4918490842153653254b140b1b67184b0b9402130632061203210)) = box19941_31_gram110_run0 := by decide +kernel

private def box19941_31_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram110_run0.bind (run row19941Orientation.signs 15 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a253))).map Grid.toRows)
private def box19941_31_gram110_run32 : Option (Grid 12) := box19941_31_gram110_run32Rows.map Grid.ofRows
private theorem box19941_31_gram110_run32_eq : (box19941_31_gram110_run0.bind (run row19941Orientation.signs 15 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a253)) = box19941_31_gram110_run32 := by decide +kernel

private theorem box19941_31_gram110_run : box19941_31_gram108_right.bind (run row19941Orientation.signs 47 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a2539062a3b192b1b671b251a051534184b0b98021306120321043ba9076b265a9b4a5b4a1b460b4918490842153653254b140b1b67184b0b9402130632061203210) = box19941_31_gram110_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a2539062a3b192b1b671b251a051534184b0b98021306120321043ba9076b265a9b4a5b4a1b460b4918490842153653254b140b1b67184b0b9402130632061203210 box19941_31_gram110_run0_eq (box19941_31_gram110_run32_eq)

def box19941_31_gram110 : Tree 12 := .close 47 0xb084849080a39062605250b140b184b092a060b49084a8b3b0a380a3a2539062a3b192b1b671b251a051534184b0b98021306120321043ba9076b265a9b4a5b4a1b460b4918490842153653254b140b1b67184b0b9402130632061203210
private theorem box19941_31_gram110_checked : box19941_31_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram110_run (by decide +kernel)

def box19941_31_gram108 : Tree 12 := .split 38 0x97819041b6a7907660b4918480a3817321539781b671a05184b064b0a63063206120a0b460b4918480a371836052653250b1b6715341403184b0632043baa8b387b381b3a0b3b073a3b143b1 4 11 (47232924770625) box19941_31_gram109 box19941_31_gram110
private theorem box19941_31_gram108_checked : box19941_31_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram108_run box19941_31_gram108_left_eq box19941_31_gram108_right_eq box19941_31_gram109_checked box19941_31_gram110_checked

def box19941_31_gram106 : Tree 12 := .split 9 0xa051a5b4a1b470b3b073b65254b1b731b031 3 11 (-125664754436261) box19941_31_gram107 box19941_31_gram108
private theorem box19941_31_gram106_checked : box19941_31_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram102_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram106_run box19941_31_gram106_left_eq box19941_31_gram106_right_eq box19941_31_gram107_checked box19941_31_gram108_checked

def box19941_31_gram102 : Tree 12 := .split 2 0xa2b5a5b4 1 11 (69642018960806) box19941_31_gram103 box19941_31_gram106
private theorem box19941_31_gram102_checked : box19941_31_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram98_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram102_run box19941_31_gram102_left_eq box19941_31_gram102_right_eq box19941_31_gram103_checked box19941_31_gram106_checked

def box19941_31_gram98 : Tree 12 := .split 11 0x65716120605250b1708165718173b073708187b381b3 4 11 (41630651223080) box19941_31_gram99 box19941_31_gram102
private theorem box19941_31_gram98_checked : box19941_31_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram98_run box19941_31_gram98_left_eq box19941_31_gram98_right_eq box19941_31_gram99_checked box19941_31_gram102_checked

def box19941_31_gram96 : Tree 12 := .split 2 0xb251b051 3 11 (-131267027983806) box19941_31_gram97 box19941_31_gram98
theorem box19941_31_gram96_checked : box19941_31_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram96_run box19941_31_gram96_left_eq box19941_31_gram96_right_eq box19941_31_gram97_checked box19941_31_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
