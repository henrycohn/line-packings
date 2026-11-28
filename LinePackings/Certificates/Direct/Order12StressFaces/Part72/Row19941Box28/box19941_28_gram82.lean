module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram60_right.bind (run row19941Orientation.signs 3 0xa1b4b251b051))).map Grid.toRows)
private def box19941_28_gram82_run0 : Option (Grid 12) := box19941_28_gram82_run0Rows.map Grid.ofRows
private theorem box19941_28_gram82_run0_eq : (box19941_28_gram60_right.bind (run row19941Orientation.signs 3 0xa1b4b251b051)) = box19941_28_gram82_run0 := by decide +kernel

private theorem box19941_28_gram82_run : box19941_28_gram60_right.bind (run row19941Orientation.signs 3 0xa1b4b251b051) = box19941_28_gram82_run0 :=
  box19941_28_gram82_run0_eq

private def box19941_28_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram82_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram82_left : Option (Grid 12) := box19941_28_gram82_leftRows.map Grid.ofRows
private theorem box19941_28_gram82_left_eq : splitChild? row19941Orientation.signs box19941_28_gram82_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram82_left := by decide +kernel

private def box19941_28_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram82_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram82_right : Option (Grid 12) := box19941_28_gram82_rightRows.map Grid.ofRows
private theorem box19941_28_gram82_right_eq : splitChild? row19941Orientation.signs box19941_28_gram82_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram82_right := by decide +kernel

private def box19941_28_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram82_left.bind (run row19941Orientation.signs 14 0xb073708193b8a8b387b381b3215365b2a3b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram83_run0 : Option (Grid 12) := box19941_28_gram83_run0Rows.map Grid.ofRows
private theorem box19941_28_gram83_run0_eq : (box19941_28_gram82_left.bind (run row19941Orientation.signs 14 0xb073708193b8a8b387b381b3215365b2a3b153b143b1b671b731b031)) = box19941_28_gram83_run0 := by decide +kernel

private theorem box19941_28_gram83_run : box19941_28_gram82_left.bind (run row19941Orientation.signs 14 0xb073708193b8a8b387b381b3215365b2a3b153b143b1b671b731b031) = box19941_28_gram83_run0 :=
  box19941_28_gram83_run0_eq

private def box19941_28_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram83_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram83_left : Option (Grid 12) := box19941_28_gram83_leftRows.map Grid.ofRows
private theorem box19941_28_gram83_left_eq : splitChild? row19941Orientation.signs box19941_28_gram83_run0 0 0 4 11 (40051258604355) false = box19941_28_gram83_left := by decide +kernel

private def box19941_28_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram83_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram83_right : Option (Grid 12) := box19941_28_gram83_rightRows.map Grid.ofRows
private theorem box19941_28_gram83_right_eq : splitChild? row19941Orientation.signs box19941_28_gram83_run0 0 0 4 11 (40051258604355) true = box19941_28_gram83_right := by decide +kernel

private def box19941_28_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram83_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671b3415341a031403184b064b021306120321043baa8b387b3a1b3b7a380a3b0732153a043b652b251b341a341534140312130321043baa3b4a1b4a0b454b143b1))).map Grid.toRows)
private def box19941_28_gram84_run0 : Option (Grid 12) := box19941_28_gram84_run0Rows.map Grid.ofRows
private theorem box19941_28_gram84_run0_eq : (box19941_28_gram83_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671b3415341a031403184b064b021306120321043baa8b387b3a1b3b7a380a3b0732153a043b652b251b341a341534140312130321043baa3b4a1b4a0b454b143b1)) = box19941_28_gram84_run0 := by decide +kernel

private def box19941_28_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram84_run0.bind (run row19941Orientation.signs 24 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671))).map Grid.toRows)
private def box19941_28_gram84_run32 : Option (Grid 12) := box19941_28_gram84_run32Rows.map Grid.ofRows
private theorem box19941_28_gram84_run32_eq : (box19941_28_gram84_run0.bind (run row19941Orientation.signs 24 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671)) = box19941_28_gram84_run32 := by decide +kernel

private theorem box19941_28_gram84_run : box19941_28_gram83_left.bind (run row19941Orientation.signs 56 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671b3415341a031403184b064b021306120321043baa8b387b3a1b3b7a380a3b0732153a043b652b251b341a341534140312130321043baa3b4a1b4a0b454b143b1) = box19941_28_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671b3415341a031403184b064b021306120321043baa8b387b3a1b3b7a380a3b0732153a043b652b251b341a341534140312130321043baa3b4a1b4a0b454b143b1 box19941_28_gram84_run0_eq (box19941_28_gram84_run32_eq)

def box19941_28_gram84 : Tree 12 := .close 56 0x809480a39062605250b19231a031403184b02130321043ba60b493849184a8b3a1b381b3a0b380a38173b0732153b671b3415341a031403184b064b021306120321043baa8b387b3a1b3b7a380a3b0732153a043b652b251b341a341534140312130321043baa3b4a1b4a0b454b143b1
private theorem box19941_28_gram84_checked : box19941_28_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram84_run (by decide +kernel)

private def box19941_28_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram83_right.bind (run row19941Orientation.signs 32 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4a0b460b49184a8b387b381b38173b073605264b150b140b1b34184b043ba80a3b073b652a0b1b251a051b341a3412130321043baa1b4a0b4215340b121303210))).map Grid.toRows)
private def box19941_28_gram85_run0 : Option (Grid 12) := box19941_28_gram85_run0Rows.map Grid.ofRows
private theorem box19941_28_gram85_run0_eq : (box19941_28_gram83_right.bind (run row19941Orientation.signs 32 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4a0b460b49184a8b387b381b38173b073605264b150b140b1b34184b043ba80a3b073b652a0b1b251a051b341a3412130321043baa1b4a0b4215340b121303210)) = box19941_28_gram85_run0 := by decide +kernel

private def box19941_28_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram85_run0.bind (run row19941Orientation.signs 27 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4))).map Grid.toRows)
private def box19941_28_gram85_run32 : Option (Grid 12) := box19941_28_gram85_run32Rows.map Grid.ofRows
private theorem box19941_28_gram85_run32_eq : (box19941_28_gram85_run0.bind (run row19941Orientation.signs 27 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4)) = box19941_28_gram85_run32 := by decide +kernel

private theorem box19941_28_gram85_run : box19941_28_gram83_right.bind (run row19941Orientation.signs 59 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4a0b460b49184a8b387b381b38173b073605264b150b140b1b34184b043ba80a3b073b652a0b1b251a051b341a3412130321043baa1b4a0b4215340b121303210) = box19941_28_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4a0b460b49184a8b387b381b38173b073605264b150b140b1b34184b043ba80a3b073b652a0b1b251a051b341a3412130321043baa1b4a0b4215340b121303210 box19941_28_gram85_run0_eq (box19941_28_gram85_run32_eq)

private def box19941_28_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram85_run32 0 0 1 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram85_left : Option (Grid 12) := box19941_28_gram85_leftRows.map Grid.ofRows
private theorem box19941_28_gram85_left_eq : splitChild? row19941Orientation.signs box19941_28_gram85_run32 0 0 1 11 (68233499468469) false = box19941_28_gram85_left := by decide +kernel

private def box19941_28_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram85_run32 0 0 1 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram85_right : Option (Grid 12) := box19941_28_gram85_rightRows.map Grid.ofRows
private theorem box19941_28_gram85_right_eq : splitChild? row19941Orientation.signs box19941_28_gram85_run32 0 0 1 11 (68233499468469) true = box19941_28_gram85_right := by decide +kernel

private def box19941_28_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram85_left.bind (run row19941Orientation.signs 32 0x8130809480a39062605292b150b140b1b981b251a05184b0b980b94021303210918481b380a3b073215390626052a5b1a3b153b192b150b140b1b251b341b031))).map Grid.toRows)
private def box19941_28_gram86_run0 : Option (Grid 12) := box19941_28_gram86_run0Rows.map Grid.ofRows
private theorem box19941_28_gram86_run0_eq : (box19941_28_gram85_left.bind (run row19941Orientation.signs 32 0x8130809480a39062605292b150b140b1b981b251a05184b0b980b94021303210918481b380a3b073215390626052a5b1a3b153b192b150b140b1b251b341b031)) = box19941_28_gram86_run0 := by decide +kernel

private theorem box19941_28_gram86_run : box19941_28_gram85_left.bind (run row19941Orientation.signs 32 0x8130809480a39062605292b150b140b1b981b251a05184b0b980b94021303210918481b380a3b073215390626052a5b1a3b153b192b150b140b1b251b341b031) = box19941_28_gram86_run0 :=
  box19941_28_gram86_run0_eq

def box19941_28_gram86 : Tree 12 := .close 32 0x8130809480a39062605292b150b140b1b981b251a05184b0b980b94021303210918481b380a3b073215390626052a5b1a3b153b192b150b140b1b251b341b031
private theorem box19941_28_gram86_checked : box19941_28_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram86_run (by decide +kernel)

private def box19941_28_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram85_right.bind (run row19941Orientation.signs 17 0x809480a39062605292b150b1b98160b49184a8b381b340b1b971b671b341b731b031))).map Grid.toRows)
private def box19941_28_gram87_run0 : Option (Grid 12) := box19941_28_gram87_run0Rows.map Grid.ofRows
private theorem box19941_28_gram87_run0_eq : (box19941_28_gram85_right.bind (run row19941Orientation.signs 17 0x809480a39062605292b150b1b98160b49184a8b381b340b1b971b671b341b731b031)) = box19941_28_gram87_run0 := by decide +kernel

private theorem box19941_28_gram87_run : box19941_28_gram85_right.bind (run row19941Orientation.signs 17 0x809480a39062605292b150b1b98160b49184a8b381b340b1b971b671b341b731b031) = box19941_28_gram87_run0 :=
  box19941_28_gram87_run0_eq

def box19941_28_gram87 : Tree 12 := .close 17 0x809480a39062605292b150b1b98160b49184a8b381b340b1b971b671b341b731b031
private theorem box19941_28_gram87_checked : box19941_28_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram87_run (by decide +kernel)

def box19941_28_gram85 : Tree 12 := .split 59 0xb26560b4653264b163b1b671b9406120907661b460b49184908464b19781b67184b06120b6a780a37183817340b19031a630632061b4a0b460b49184a8b387b381b38173b073605264b150b140b1b34184b043ba80a3b073b652a0b1b251a051b341a3412130321043baa1b4a0b4215340b121303210 1 11 (68233499468469) box19941_28_gram86 box19941_28_gram87
private theorem box19941_28_gram85_checked : box19941_28_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram85_run box19941_28_gram85_left_eq box19941_28_gram85_right_eq box19941_28_gram86_checked box19941_28_gram87_checked

def box19941_28_gram83 : Tree 12 := .split 14 0xb073708193b8a8b387b381b3215365b2a3b153b143b1b671b731b031 4 11 (40051258604355) box19941_28_gram84 box19941_28_gram85
private theorem box19941_28_gram83_checked : box19941_28_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram83_run box19941_28_gram83_left_eq box19941_28_gram83_right_eq box19941_28_gram84_checked box19941_28_gram85_checked

private def box19941_28_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram82_right.bind (run row19941Orientation.signs 10 0x65716120605250b165718173b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram88_run0 : Option (Grid 12) := box19941_28_gram88_run0Rows.map Grid.ofRows
private theorem box19941_28_gram88_run0_eq : (box19941_28_gram82_right.bind (run row19941Orientation.signs 10 0x65716120605250b165718173b073708187b381b3)) = box19941_28_gram88_run0 := by decide +kernel

private theorem box19941_28_gram88_run : box19941_28_gram82_right.bind (run row19941Orientation.signs 10 0x65716120605250b165718173b073708187b381b3) = box19941_28_gram88_run0 :=
  box19941_28_gram88_run0_eq

private def box19941_28_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram88_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram88_left : Option (Grid 12) := box19941_28_gram88_leftRows.map Grid.ofRows
private theorem box19941_28_gram88_left_eq : splitChild? row19941Orientation.signs box19941_28_gram88_run0 0 0 4 11 (40051258604355) false = box19941_28_gram88_left := by decide +kernel

private def box19941_28_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram88_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram88_right : Option (Grid 12) := box19941_28_gram88_rightRows.map Grid.ofRows
private theorem box19941_28_gram88_right_eq : splitChild? row19941Orientation.signs box19941_28_gram88_run0 0 0 4 11 (40051258604355) true = box19941_28_gram88_right := by decide +kernel

private def box19941_28_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram88_left.bind (run row19941Orientation.signs 30 0xb652605260b4b073215365327081b671b251534150314031213063206120321043baa8b387b3b7a3b65260522153a341534143baa3b4a1b454b143b1))).map Grid.toRows)
private def box19941_28_gram89_run0 : Option (Grid 12) := box19941_28_gram89_run0Rows.map Grid.ofRows
private theorem box19941_28_gram89_run0_eq : (box19941_28_gram88_left.bind (run row19941Orientation.signs 30 0xb652605260b4b073215365327081b671b251534150314031213063206120321043baa8b387b3b7a3b65260522153a341534143baa3b4a1b454b143b1)) = box19941_28_gram89_run0 := by decide +kernel

private theorem box19941_28_gram89_run : box19941_28_gram88_left.bind (run row19941Orientation.signs 30 0xb652605260b4b073215365327081b671b251534150314031213063206120321043baa8b387b3b7a3b65260522153a341534143baa3b4a1b454b143b1) = box19941_28_gram89_run0 :=
  box19941_28_gram89_run0_eq

private def box19941_28_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram89_run0 0 0 1 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram89_left : Option (Grid 12) := box19941_28_gram89_leftRows.map Grid.ofRows
private theorem box19941_28_gram89_left_eq : splitChild? row19941Orientation.signs box19941_28_gram89_run0 0 0 1 11 (68233499468469) false = box19941_28_gram89_left := by decide +kernel

private def box19941_28_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram89_run0 0 0 1 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram89_right : Option (Grid 12) := box19941_28_gram89_rightRows.map Grid.ofRows
private theorem box19941_28_gram89_right_eq : splitChild? row19941Orientation.signs box19941_28_gram89_run0 0 0 1 11 (68233499468469) true = box19941_28_gram89_right := by decide +kernel

private def box19941_28_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram89_left.bind (run row19941Orientation.signs 32 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b65421535062b6526052b671b251534184b064b061b0213065206320321060b42153b6526052653254b143b150b140b1b671b251b051b03164b02130632061203210))).map Grid.toRows)
private def box19941_28_gram90_run0 : Option (Grid 12) := box19941_28_gram90_run0Rows.map Grid.ofRows
private theorem box19941_28_gram90_run0_eq : (box19941_28_gram89_left.bind (run row19941Orientation.signs 32 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b65421535062b6526052b671b251534184b064b061b0213065206320321060b42153b6526052653254b143b150b140b1b671b251b051b03164b02130632061203210)) = box19941_28_gram90_run0 := by decide +kernel

private def box19941_28_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram90_run0.bind (run row19941Orientation.signs 18 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b654))).map Grid.toRows)
private def box19941_28_gram90_run32 : Option (Grid 12) := box19941_28_gram90_run32Rows.map Grid.ofRows
private theorem box19941_28_gram90_run32_eq : (box19941_28_gram90_run0.bind (run row19941Orientation.signs 18 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b654)) = box19941_28_gram90_run32 := by decide +kernel

private theorem box19941_28_gram90_run : box19941_28_gram89_left.bind (run row19941Orientation.signs 50 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b65421535062b6526052b671b251534184b064b061b0213065206320321060b42153b6526052653254b143b150b140b1b671b251b051b03164b02130632061203210) = box19941_28_gram90_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b65421535062b6526052b671b251534184b064b061b0213065206320321060b42153b6526052653254b143b150b140b1b671b251b051b03164b02130632061203210 box19941_28_gram90_run0_eq (box19941_28_gram90_run32_eq)

def box19941_28_gram90 : Tree 12 := .close 50 0x6540653060b4b0545062b65260526532b25164b0b680635021306520321060b48694b65421535062b6526052b671b251534184b064b061b0213065206320321060b42153b6526052653254b143b150b140b1b671b251b051b03164b02130632061203210
private theorem box19941_28_gram90_checked : box19941_28_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram90_run (by decide +kernel)

private def box19941_28_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram89_right.bind (run row19941Orientation.signs 32 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a380a32153a043b671a671a051a3415341403184b064b021306120321043baa5b4a1b460b4a8b3a1b381b380a3b073a04354b1a3b143b1a0b170b1b671b051b731))).map Grid.toRows)
private def box19941_28_gram91_run0 : Option (Grid 12) := box19941_28_gram91_run0Rows.map Grid.ofRows
private theorem box19941_28_gram91_run0_eq : (box19941_28_gram89_right.bind (run row19941Orientation.signs 32 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a380a32153a043b671a671a051a3415341403184b064b021306120321043baa5b4a1b460b4a8b3a1b381b380a3b073a04354b1a3b143b1a0b170b1b671b051b731)) = box19941_28_gram91_run0 := by decide +kernel

private def box19941_28_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram91_run0.bind (run row19941Orientation.signs 32 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a3))).map Grid.toRows)
private def box19941_28_gram91_run32 : Option (Grid 12) := box19941_28_gram91_run32Rows.map Grid.ofRows
private theorem box19941_28_gram91_run32_eq : (box19941_28_gram91_run0.bind (run row19941Orientation.signs 32 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a3)) = box19941_28_gram91_run32 := by decide +kernel

private def box19941_28_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram91_run32.bind (run row19941Orientation.signs 14 0x809490626052653292b1503184b0b980b9402130632032109076b265))).map Grid.toRows)
private def box19941_28_gram91_run64 : Option (Grid 12) := box19941_28_gram91_run64Rows.map Grid.ofRows
private theorem box19941_28_gram91_run64_eq : (box19941_28_gram91_run32.bind (run row19941Orientation.signs 14 0x809490626052653292b1503184b0b980b9402130632032109076b265)) = box19941_28_gram91_run64 := by decide +kernel

private theorem box19941_28_gram91_run : box19941_28_gram89_right.bind (run row19941Orientation.signs 78 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a380a32153a043b671a671a051a3415341403184b064b021306120321043baa5b4a1b460b4a8b3a1b381b380a3b073a04354b1a3b143b1a0b170b1b671b051b731) = box19941_28_gram91_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a380a32153a043b671a671a051a3415341403184b064b021306120321043baa5b4a1b460b4a8b3a1b381b380a3b073a04354b1a3b143b1a0b170b1b671b051b731 box19941_28_gram91_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a3 box19941_28_gram91_run32_eq (box19941_28_gram91_run64_eq))

def box19941_28_gram91 : Tree 12 := .close 78 0x809490626052653292b1503184b0b980b9402130632032109076b26560b49184908481a3b0a380a32153605265329781b671b251a051534190415031403184b064b0213063206120321043bab6a760b49184a8b3a0b3b7a387a3b0a380a32153a043b671a671a051a3415341403184b064b021306120321043baa5b4a1b460b4a8b3a1b381b380a3b073a04354b1a3b143b1a0b170b1b671b051b731
private theorem box19941_28_gram91_checked : box19941_28_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram91_run (by decide +kernel)

def box19941_28_gram89 : Tree 12 := .split 30 0xb652605260b4b073215365327081b671b251534150314031213063206120321043baa8b387b3b7a3b65260522153a341534143baa3b4a1b454b143b1 1 11 (68233499468469) box19941_28_gram90 box19941_28_gram91
private theorem box19941_28_gram89_checked : box19941_28_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram89_run box19941_28_gram89_left_eq box19941_28_gram89_right_eq box19941_28_gram90_checked box19941_28_gram91_checked

private theorem box19941_28_gram92_run : box19941_28_gram88_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram88_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram88_right

private def box19941_28_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram88_right 0 0 1 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram92_left : Option (Grid 12) := box19941_28_gram92_leftRows.map Grid.ofRows
private theorem box19941_28_gram92_left_eq : splitChild? row19941Orientation.signs box19941_28_gram88_right 0 0 1 11 (68233499468469) false = box19941_28_gram92_left := by decide +kernel

private def box19941_28_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram88_right 0 0 1 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram92_right : Option (Grid 12) := box19941_28_gram92_rightRows.map Grid.ofRows
private theorem box19941_28_gram92_right_eq : splitChild? row19941Orientation.signs box19941_28_gram88_right 0 0 1 11 (68233499468469) true = box19941_28_gram92_right := by decide +kernel

private def box19941_28_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram92_left.bind (run row19941Orientation.signs 32 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130321086942153605265326351534184b064b061b0431080b36052653250b140b1b671b0316320612060b4b073b652605254b170b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_28_gram93_run0 : Option (Grid 12) := box19941_28_gram93_run0Rows.map Grid.ofRows
private theorem box19941_28_gram93_run0_eq : (box19941_28_gram92_left.bind (run row19941Orientation.signs 32 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130321086942153605265326351534184b064b061b0431080b36052653250b140b1b671b0316320612060b4b073b652605254b170b150b140b1b671b251b051b731)) = box19941_28_gram93_run0 := by decide +kernel

private def box19941_28_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram93_run0.bind (run row19941Orientation.signs 20 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130))).map Grid.toRows)
private def box19941_28_gram93_run32 : Option (Grid 12) := box19941_28_gram93_run32Rows.map Grid.ofRows
private theorem box19941_28_gram93_run32_eq : (box19941_28_gram93_run0.bind (run row19941Orientation.signs 20 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130)) = box19941_28_gram93_run32 := by decide +kernel

private theorem box19941_28_gram93_run : box19941_28_gram92_left.bind (run row19941Orientation.signs 52 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130321086942153605265326351534184b064b061b0431080b36052653250b140b1b671b0316320612060b4b073b652605254b170b150b140b1b671b251b051b731) = box19941_28_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130321086942153605265326351534184b064b061b0431080b36052653250b140b1b671b0316320612060b4b073b652605254b170b150b140b1b671b251b051b731 box19941_28_gram93_run0_eq (box19941_28_gram93_run32_eq)

def box19941_28_gram93 : Tree 12 := .close 52 0x6540652060b4b654b0545062605264b1652061b460b4b652605265326351b25164b061b0b6802130321086942153605265326351534184b064b061b0431080b36052653250b140b1b671b0316320612060b4b073b652605254b170b150b140b1b671b251b051b731
private theorem box19941_28_gram93_checked : box19941_28_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram93_run (by decide +kernel)

private def box19941_28_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram92_right.bind (run row19941Orientation.signs 32 0xa0b460b4b652605250b140b1b671b251a05184b0612060b4a8b37183b07360526532a3b150b140b17081b6716320a5b4a1b481b3b073b652605254b1b051b731))).map Grid.toRows)
private def box19941_28_gram94_run0 : Option (Grid 12) := box19941_28_gram94_run0Rows.map Grid.ofRows
private theorem box19941_28_gram94_run0_eq : (box19941_28_gram92_right.bind (run row19941Orientation.signs 32 0xa0b460b4b652605250b140b1b671b251a05184b0612060b4a8b37183b07360526532a3b150b140b17081b6716320a5b4a1b481b3b073b652605254b1b051b731)) = box19941_28_gram94_run0 := by decide +kernel

private theorem box19941_28_gram94_run : box19941_28_gram92_right.bind (run row19941Orientation.signs 32 0xa0b460b4b652605250b140b1b671b251a05184b0612060b4a8b37183b07360526532a3b150b140b17081b6716320a5b4a1b481b3b073b652605254b1b051b731) = box19941_28_gram94_run0 :=
  box19941_28_gram94_run0_eq

private def box19941_28_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram94_run0 0 0 3 11 (-124597981196698) false).map Grid.toRows)
private def box19941_28_gram94_left : Option (Grid 12) := box19941_28_gram94_leftRows.map Grid.ofRows
private theorem box19941_28_gram94_left_eq : splitChild? row19941Orientation.signs box19941_28_gram94_run0 0 0 3 11 (-124597981196698) false = box19941_28_gram94_left := by decide +kernel

private def box19941_28_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram94_run0 0 0 3 11 (-124597981196698) true).map Grid.toRows)
private def box19941_28_gram94_right : Option (Grid 12) := box19941_28_gram94_rightRows.map Grid.ofRows
private theorem box19941_28_gram94_right_eq : splitChild? row19941Orientation.signs box19941_28_gram94_run0 0 0 3 11 (-124597981196698) true = box19941_28_gram94_right := by decide +kernel

private def box19941_28_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram94_left.bind (run row19941Orientation.signs 32 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532a0b150b140b19781b6715341753184b064b0a63021306120321043bab6a760b49184a8b387b381b380a3b0732153a3b153b1a0b1b671b731b031a63063206120))).map Grid.toRows)
private def box19941_28_gram95_run0 : Option (Grid 12) := box19941_28_gram95_run0Rows.map Grid.ofRows
private theorem box19941_28_gram95_run0_eq : (box19941_28_gram94_left.bind (run row19941Orientation.signs 32 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532a0b150b140b19781b6715341753184b064b0a63021306120321043bab6a760b49184a8b387b381b380a3b0732153a3b153b1a0b1b671b731b031a63063206120)) = box19941_28_gram95_run0 := by decide +kernel

private def box19941_28_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram95_run0.bind (run row19941Orientation.signs 32 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532))).map Grid.toRows)
private def box19941_28_gram95_run32 : Option (Grid 12) := box19941_28_gram95_run32Rows.map Grid.ofRows
private theorem box19941_28_gram95_run32_eq : (box19941_28_gram95_run0.bind (run row19941Orientation.signs 32 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532)) = box19941_28_gram95_run32 := by decide +kernel

private def box19941_28_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram95_run32.bind (run row19941Orientation.signs 3 0x9084906292b1))).map Grid.toRows)
private def box19941_28_gram95_run64 : Option (Grid 12) := box19941_28_gram95_run64Rows.map Grid.ofRows
private theorem box19941_28_gram95_run64_eq : (box19941_28_gram95_run32.bind (run row19941Orientation.signs 3 0x9084906292b1)) = box19941_28_gram95_run64 := by decide +kernel

private theorem box19941_28_gram95_run : box19941_28_gram94_left.bind (run row19941Orientation.signs 67 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532a0b150b140b19781b6715341753184b064b0a63021306120321043bab6a760b49184a8b387b381b380a3b0732153a3b153b1a0b1b671b731b031a63063206120) = box19941_28_gram95_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532a0b150b140b19781b6715341753184b064b0a63021306120321043bab6a760b49184a8b387b381b380a3b0732153a3b153b1a0b1b671b731b031a63063206120 box19941_28_gram95_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532 box19941_28_gram95_run32_eq (box19941_28_gram95_run64_eq))

def box19941_28_gram95 : Tree 12 := .close 67 0x9084906292b18490b98060b4918480a39062b671927197617261b251a051904184b064b0618021303210b6a7b26561b4a0b460b48694918480a3718381737253215360526532a0b150b140b19781b6715341753184b064b0a63021306120321043bab6a760b49184a8b387b381b380a3b0732153a3b153b1a0b1b671b731b031a63063206120
private theorem box19941_28_gram95_checked : box19941_28_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram94_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram95_run (by decide +kernel)

private def box19941_28_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram94_right.bind (run row19941Orientation.signs 22 0xb65161b0b6406540b630632060b4b6545062605264b0652060b46052653264b150b140b1b671b03163206120))).map Grid.toRows)
private def box19941_28_gram96_run0 : Option (Grid 12) := box19941_28_gram96_run0Rows.map Grid.ofRows
private theorem box19941_28_gram96_run0_eq : (box19941_28_gram94_right.bind (run row19941Orientation.signs 22 0xb65161b0b6406540b630632060b4b6545062605264b0652060b46052653264b150b140b1b671b03163206120)) = box19941_28_gram96_run0 := by decide +kernel

private theorem box19941_28_gram96_run : box19941_28_gram94_right.bind (run row19941Orientation.signs 22 0xb65161b0b6406540b630632060b4b6545062605264b0652060b46052653264b150b140b1b671b03163206120) = box19941_28_gram96_run0 :=
  box19941_28_gram96_run0_eq

def box19941_28_gram96 : Tree 12 := .close 22 0xb65161b0b6406540b630632060b4b6545062605264b0652060b46052653264b150b140b1b671b03163206120
private theorem box19941_28_gram96_checked : box19941_28_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram96_run (by decide +kernel)

def box19941_28_gram94 : Tree 12 := .split 32 0xa0b460b4b652605250b140b1b671b251a05184b0612060b4a8b37183b07360526532a3b150b140b17081b6716320a5b4a1b481b3b073b652605254b1b051b731 3 11 (-124597981196698) box19941_28_gram95 box19941_28_gram96
private theorem box19941_28_gram94_checked : box19941_28_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram94_run box19941_28_gram94_left_eq box19941_28_gram94_right_eq box19941_28_gram95_checked box19941_28_gram96_checked

def box19941_28_gram92 : Tree 12 := .split 0 0x0 1 11 (68233499468469) box19941_28_gram93 box19941_28_gram94
private theorem box19941_28_gram92_checked : box19941_28_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram92_run box19941_28_gram92_left_eq box19941_28_gram92_right_eq box19941_28_gram93_checked box19941_28_gram94_checked

def box19941_28_gram88 : Tree 12 := .split 10 0x65716120605250b165718173b073708187b381b3 4 11 (40051258604355) box19941_28_gram89 box19941_28_gram92
private theorem box19941_28_gram88_checked : box19941_28_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram88_run box19941_28_gram88_left_eq box19941_28_gram88_right_eq box19941_28_gram89_checked box19941_28_gram92_checked

def box19941_28_gram82 : Tree 12 := .split 3 0xa1b4b251b051 3 11 (-130234429369521) box19941_28_gram83 box19941_28_gram88
theorem box19941_28_gram82_checked : box19941_28_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram82_run box19941_28_gram82_left_eq box19941_28_gram82_right_eq box19941_28_gram83_checked box19941_28_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
