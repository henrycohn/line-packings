module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram286_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_26_gram287_run0 : Option (Grid 12) := box19941_26_gram287_run0Rows.map Grid.ofRows
private theorem box19941_26_gram287_run0_eq : (box19941_26_gram286_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_26_gram287_run0 := by decide +kernel

private theorem box19941_26_gram287_run : box19941_26_gram286_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_26_gram287_run0 :=
  box19941_26_gram287_run0_eq

private def box19941_26_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram287_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram287_left : Option (Grid 12) := box19941_26_gram287_leftRows.map Grid.ofRows
private theorem box19941_26_gram287_left_eq : splitChild? row19941Orientation.signs box19941_26_gram287_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram287_left := by decide +kernel

private def box19941_26_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram287_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram287_right : Option (Grid 12) := box19941_26_gram287_rightRows.map Grid.ofRows
private theorem box19941_26_gram287_right_eq : splitChild? row19941Orientation.signs box19941_26_gram287_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram287_right := by decide +kernel

private def box19941_26_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram287_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731))).map Grid.toRows)
private def box19941_26_gram288_run0 : Option (Grid 12) := box19941_26_gram288_run0Rows.map Grid.ofRows
private theorem box19941_26_gram288_run0_eq : (box19941_26_gram287_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731)) = box19941_26_gram288_run0 := by decide +kernel

private theorem box19941_26_gram288_run : box19941_26_gram287_left.bind (run row19941Orientation.signs 10 0x653265206320605250b1b073708187b381b3b731) = box19941_26_gram288_run0 :=
  box19941_26_gram288_run0_eq

private def box19941_26_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram288_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram288_left : Option (Grid 12) := box19941_26_gram288_leftRows.map Grid.ofRows
private theorem box19941_26_gram288_left_eq : splitChild? row19941Orientation.signs box19941_26_gram288_run0 0 0 4 11 (61637225061036) false = box19941_26_gram288_left := by decide +kernel

private def box19941_26_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram288_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram288_right : Option (Grid 12) := box19941_26_gram288_rightRows.map Grid.ofRows
private theorem box19941_26_gram288_right_eq : splitChild? row19941Orientation.signs box19941_26_gram288_run0 0 0 4 11 (61637225061036) true = box19941_26_gram288_right := by decide +kernel

private def box19941_26_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram288_left.bind (run row19941Orientation.signs 14 0x615265326320605250b1a341b0734351a051705175baa5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram289_run0 : Option (Grid 12) := box19941_26_gram289_run0Rows.map Grid.ofRows
private theorem box19941_26_gram289_run0_eq : (box19941_26_gram288_left.bind (run row19941Orientation.signs 14 0x615265326320605250b1a341b0734351a051705175baa5b4a1b454b1)) = box19941_26_gram289_run0 := by decide +kernel

private theorem box19941_26_gram289_run : box19941_26_gram288_left.bind (run row19941Orientation.signs 14 0x615265326320605250b1a341b0734351a051705175baa5b4a1b454b1) = box19941_26_gram289_run0 :=
  box19941_26_gram289_run0_eq

private def box19941_26_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram289_run0 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram289_left : Option (Grid 12) := box19941_26_gram289_leftRows.map Grid.ofRows
private theorem box19941_26_gram289_left_eq : splitChild? row19941Orientation.signs box19941_26_gram289_run0 0 0 1 11 (78614691540390) false = box19941_26_gram289_left := by decide +kernel

private def box19941_26_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram289_run0 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram289_right : Option (Grid 12) := box19941_26_gram289_rightRows.map Grid.ofRows
private theorem box19941_26_gram289_right_eq : splitChild? row19941Orientation.signs box19941_26_gram289_run0 0 0 1 11 (78614691540390) true = box19941_26_gram289_right := by decide +kernel

private def box19941_26_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram289_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320a0b460b4b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram290_run0 : Option (Grid 12) := box19941_26_gram290_run0Rows.map Grid.ofRows
private theorem box19941_26_gram290_run0_eq : (box19941_26_gram289_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320a0b460b4b652605250b140b1b671b251b051b731b031)) = box19941_26_gram290_run0 := by decide +kernel

private theorem box19941_26_gram290_run : box19941_26_gram289_left.bind (run row19941Orientation.signs 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320a0b460b4b652605250b140b1b671b251b051b731b031) = box19941_26_gram290_run0 :=
  box19941_26_gram290_run0_eq

def box19941_26_gram290 : Tree 12 := .close 23 0xb064b65460526532b671635164b061b0b6a0b730a6306320a0b460b4b652605250b140b1b671b251b051b731b031
private theorem box19941_26_gram290_checked : box19941_26_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram289_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram290_run (by decide +kernel)

private def box19941_26_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram289_right.bind (run row19941Orientation.signs 17 0xb6a7b671a63063206120605250b140b171ba70b3b07354b1a3b1a0b170b1b051b731))).map Grid.toRows)
private def box19941_26_gram291_run0 : Option (Grid 12) := box19941_26_gram291_run0Rows.map Grid.ofRows
private theorem box19941_26_gram291_run0_eq : (box19941_26_gram289_right.bind (run row19941Orientation.signs 17 0xb6a7b671a63063206120605250b140b171ba70b3b07354b1a3b1a0b170b1b051b731)) = box19941_26_gram291_run0 := by decide +kernel

private theorem box19941_26_gram291_run : box19941_26_gram289_right.bind (run row19941Orientation.signs 17 0xb6a7b671a63063206120605250b140b171ba70b3b07354b1a3b1a0b170b1b051b731) = box19941_26_gram291_run0 :=
  box19941_26_gram291_run0_eq

private def box19941_26_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram291_run0 0 0 3 11 (-112569624499099) false).map Grid.toRows)
private def box19941_26_gram291_left : Option (Grid 12) := box19941_26_gram291_leftRows.map Grid.ofRows
private theorem box19941_26_gram291_left_eq : splitChild? row19941Orientation.signs box19941_26_gram291_run0 0 0 3 11 (-112569624499099) false = box19941_26_gram291_left := by decide +kernel

private def box19941_26_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram291_run0 0 0 3 11 (-112569624499099) true).map Grid.toRows)
private def box19941_26_gram291_right : Option (Grid 12) := box19941_26_gram291_rightRows.map Grid.ofRows
private theorem box19941_26_gram291_right_eq : splitChild? row19941Orientation.signs box19941_26_gram291_run0 0 0 3 11 (-112569624499099) true = box19941_26_gram291_right := by decide +kernel

private def box19941_26_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram291_left.bind (run row19941Orientation.signs 32 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781b671b251904184b064b06120b6a791848173807321536052653250b140b1b671534184b0a630612043ba71ba60b487b381b380b370b3b073a3b1b671b73164b0))).map Grid.toRows)
private def box19941_26_gram292_run0 : Option (Grid 12) := box19941_26_gram292_run0Rows.map Grid.ofRows
private theorem box19941_26_gram292_run0_eq : (box19941_26_gram291_left.bind (run row19941Orientation.signs 32 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781b671b251904184b064b06120b6a791848173807321536052653250b140b1b671534184b0a630612043ba71ba60b487b381b380b370b3b073a3b1b671b73164b0)) = box19941_26_gram292_run0 := by decide +kernel

private def box19941_26_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram292_run0.bind (run row19941Orientation.signs 28 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781))).map Grid.toRows)
private def box19941_26_gram292_run32 : Option (Grid 12) := box19941_26_gram292_run32Rows.map Grid.ofRows
private theorem box19941_26_gram292_run32_eq : (box19941_26_gram292_run0.bind (run row19941Orientation.signs 28 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781)) = box19941_26_gram292_run32 := by decide +kernel

private theorem box19941_26_gram292_run : box19941_26_gram291_left.bind (run row19941Orientation.signs 60 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781b671b251904184b064b06120b6a791848173807321536052653250b140b1b671534184b0a630612043ba71ba60b487b381b380b370b3b073a3b1b671b73164b0) = box19941_26_gram292_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781b671b251904184b064b06120b6a791848173807321536052653250b140b1b671534184b0a630612043ba71ba60b487b381b380b370b3b073a3b1b671b73164b0 box19941_26_gram292_run0_eq (box19941_26_gram292_run32_eq)

def box19941_26_gram292 : Tree 12 := .close 60 0x4098809490626052653292b16351b9806180b94021303210b26560b42153906292b190b1b980b680b94021303210907660b4869491849781b671b251904184b064b06120b6a791848173807321536052653250b140b1b671534184b0a630612043ba71ba60b487b381b380b370b3b073a3b1b671b73164b0
private theorem box19941_26_gram292_checked : box19941_26_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram292_run (by decide +kernel)

private def box19941_26_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram291_right.bind (run row19941Orientation.signs 11 0x654065306320531060b46052653250b140b1b03164b0))).map Grid.toRows)
private def box19941_26_gram293_run0 : Option (Grid 12) := box19941_26_gram293_run0Rows.map Grid.ofRows
private theorem box19941_26_gram293_run0_eq : (box19941_26_gram291_right.bind (run row19941Orientation.signs 11 0x654065306320531060b46052653250b140b1b03164b0)) = box19941_26_gram293_run0 := by decide +kernel

private theorem box19941_26_gram293_run : box19941_26_gram291_right.bind (run row19941Orientation.signs 11 0x654065306320531060b46052653250b140b1b03164b0) = box19941_26_gram293_run0 :=
  box19941_26_gram293_run0_eq

def box19941_26_gram293 : Tree 12 := .close 11 0x654065306320531060b46052653250b140b1b03164b0
private theorem box19941_26_gram293_checked : box19941_26_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram293_run (by decide +kernel)

def box19941_26_gram291 : Tree 12 := .split 17 0xb6a7b671a63063206120605250b140b171ba70b3b07354b1a3b1a0b170b1b051b731 3 11 (-112569624499099) box19941_26_gram292 box19941_26_gram293
private theorem box19941_26_gram291_checked : box19941_26_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram289_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram291_run box19941_26_gram291_left_eq box19941_26_gram291_right_eq box19941_26_gram292_checked box19941_26_gram293_checked

def box19941_26_gram289 : Tree 12 := .split 14 0x615265326320605250b1a341b0734351a051705175baa5b4a1b454b1 1 11 (78614691540390) box19941_26_gram290 box19941_26_gram291
private theorem box19941_26_gram289_checked : box19941_26_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram288_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram289_run box19941_26_gram289_left_eq box19941_26_gram289_right_eq box19941_26_gram290_checked box19941_26_gram291_checked

private def box19941_26_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram288_right.bind (run row19941Orientation.signs 14 0x6175615265326320605250b1b073a051703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram294_run0 : Option (Grid 12) := box19941_26_gram294_run0Rows.map Grid.ofRows
private theorem box19941_26_gram294_run0_eq : (box19941_26_gram288_right.bind (run row19941Orientation.signs 14 0x6175615265326320605250b1b073a051703175ba71baa5b4a1b454b1)) = box19941_26_gram294_run0 := by decide +kernel

private theorem box19941_26_gram294_run : box19941_26_gram288_right.bind (run row19941Orientation.signs 14 0x6175615265326320605250b1b073a051703175ba71baa5b4a1b454b1) = box19941_26_gram294_run0 :=
  box19941_26_gram294_run0_eq

private def box19941_26_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram294_run0 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram294_left : Option (Grid 12) := box19941_26_gram294_leftRows.map Grid.ofRows
private theorem box19941_26_gram294_left_eq : splitChild? row19941Orientation.signs box19941_26_gram294_run0 0 0 1 11 (78614691540390) false = box19941_26_gram294_left := by decide +kernel

private def box19941_26_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram294_run0 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram294_right : Option (Grid 12) := box19941_26_gram294_rightRows.map Grid.ofRows
private theorem box19941_26_gram294_right_eq : splitChild? row19941Orientation.signs box19941_26_gram294_run0 0 0 1 11 (78614691540390) true = box19941_26_gram294_right := by decide +kernel

private def box19941_26_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram294_left.bind (run row19941Orientation.signs 24 0x10b5b0646052653264b1b6a1b671635161b0b730a63071baa1b4a0b4b6526052a3b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram295_run0 : Option (Grid 12) := box19941_26_gram295_run0Rows.map Grid.ofRows
private theorem box19941_26_gram295_run0_eq : (box19941_26_gram294_left.bind (run row19941Orientation.signs 24 0x10b5b0646052653264b1b6a1b671635161b0b730a63071baa1b4a0b4b6526052a3b150b140b1b671b251b051b731b031)) = box19941_26_gram295_run0 := by decide +kernel

private theorem box19941_26_gram295_run : box19941_26_gram294_left.bind (run row19941Orientation.signs 24 0x10b5b0646052653264b1b6a1b671635161b0b730a63071baa1b4a0b4b6526052a3b150b140b1b671b251b051b731b031) = box19941_26_gram295_run0 :=
  box19941_26_gram295_run0_eq

def box19941_26_gram295 : Tree 12 := .close 24 0x10b5b0646052653264b1b6a1b671635161b0b730a63071baa1b4a0b4b6526052a3b150b140b1b671b251b051b731b031
private theorem box19941_26_gram295_checked : box19941_26_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram294_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram295_run (by decide +kernel)

private def box19941_26_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram294_right.bind (run row19941Orientation.signs 32 0x637561b461526532b6a1b6716375a65361526532637561b46532b6716375653264b163756532637565326375653275b1632075ba71bab6a7a5b4a1b4a653605254b1a3b150b140b1b051b731))).map Grid.toRows)
private def box19941_26_gram296_run0 : Option (Grid 12) := box19941_26_gram296_run0Rows.map Grid.ofRows
private theorem box19941_26_gram296_run0_eq : (box19941_26_gram294_right.bind (run row19941Orientation.signs 32 0x637561b461526532b6a1b6716375a65361526532637561b46532b6716375653264b163756532637565326375653275b1632075ba71bab6a7a5b4a1b4a653605254b1a3b150b140b1b051b731)) = box19941_26_gram296_run0 := by decide +kernel

private def box19941_26_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram296_run0.bind (run row19941Orientation.signs 6 0x637561b461526532b6a1b671))).map Grid.toRows)
private def box19941_26_gram296_run32 : Option (Grid 12) := box19941_26_gram296_run32Rows.map Grid.ofRows
private theorem box19941_26_gram296_run32_eq : (box19941_26_gram296_run0.bind (run row19941Orientation.signs 6 0x637561b461526532b6a1b671)) = box19941_26_gram296_run32 := by decide +kernel

private theorem box19941_26_gram296_run : box19941_26_gram294_right.bind (run row19941Orientation.signs 38 0x637561b461526532b6a1b6716375a65361526532637561b46532b6716375653264b163756532637565326375653275b1632075ba71bab6a7a5b4a1b4a653605254b1a3b150b140b1b051b731) = box19941_26_gram296_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x637561b461526532b6a1b6716375a65361526532637561b46532b6716375653264b163756532637565326375653275b1632075ba71bab6a7a5b4a1b4a653605254b1a3b150b140b1b051b731 box19941_26_gram296_run0_eq (box19941_26_gram296_run32_eq)

private def box19941_26_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram296_run32 0 0 3 11 (-112569624499099) false).map Grid.toRows)
private def box19941_26_gram296_left : Option (Grid 12) := box19941_26_gram296_leftRows.map Grid.ofRows
private theorem box19941_26_gram296_left_eq : splitChild? row19941Orientation.signs box19941_26_gram296_run32 0 0 3 11 (-112569624499099) false = box19941_26_gram296_left := by decide +kernel

private def box19941_26_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram296_run32 0 0 3 11 (-112569624499099) true).map Grid.toRows)
private def box19941_26_gram296_right : Option (Grid 12) := box19941_26_gram296_rightRows.map Grid.ofRows
private theorem box19941_26_gram296_right_eq : splitChild? row19941Orientation.signs box19941_26_gram296_run32 0 0 3 11 (-112569624499099) true = box19941_26_gram296_right := by decide +kernel

private def box19941_26_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram296_left.bind (run row19941Orientation.signs 32 0xb064b054b063b653536250626052653264b150b140b1b6a1536163b0b6306130321021b5b26561b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073653264b1b6a1b671b731))).map Grid.toRows)
private def box19941_26_gram297_run0 : Option (Grid 12) := box19941_26_gram297_run0Rows.map Grid.ofRows
private theorem box19941_26_gram297_run0_eq : (box19941_26_gram296_left.bind (run row19941Orientation.signs 32 0xb064b054b063b653536250626052653264b150b140b1b6a1536163b0b6306130321021b5b26561b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073653264b1b6a1b671b731)) = box19941_26_gram297_run0 := by decide +kernel

private def box19941_26_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram297_run0.bind (run row19941Orientation.signs 12 0xb064b054b063b653536250626052653264b150b140b1b6a1))).map Grid.toRows)
private def box19941_26_gram297_run32 : Option (Grid 12) := box19941_26_gram297_run32Rows.map Grid.ofRows
private theorem box19941_26_gram297_run32_eq : (box19941_26_gram297_run0.bind (run row19941Orientation.signs 12 0xb064b054b063b653536250626052653264b150b140b1b6a1)) = box19941_26_gram297_run32 := by decide +kernel

private theorem box19941_26_gram297_run : box19941_26_gram296_left.bind (run row19941Orientation.signs 44 0xb064b054b063b653536250626052653264b150b140b1b6a1536163b0b6306130321021b5b26561b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073653264b1b6a1b671b731) = box19941_26_gram297_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb064b054b063b653536250626052653264b150b140b1b6a1536163b0b6306130321021b5b26561b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073653264b1b6a1b671b731 box19941_26_gram297_run0_eq (box19941_26_gram297_run32_eq)

def box19941_26_gram297 : Tree 12 := .close 44 0xb064b054b063b653536250626052653264b150b140b1b6a1536163b0b6306130321021b5b26561b460b4b654b054b06350626052653264b150b140b1b6a163b061b0b630b6a761b460b4b654b073653264b1b6a1b671b731
private theorem box19941_26_gram297_checked : box19941_26_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram296_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram297_run (by decide +kernel)

private def box19941_26_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram296_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_26_gram298_run0 : Option (Grid 12) := box19941_26_gram298_run0Rows.map Grid.ofRows
private theorem box19941_26_gram298_run0_eq : (box19941_26_gram296_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031)) = box19941_26_gram298_run0 := by decide +kernel

private theorem box19941_26_gram298_run : box19941_26_gram296_right.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031) = box19941_26_gram298_run0 :=
  box19941_26_gram298_run0_eq

def box19941_26_gram298 : Tree 12 := .close 7 0x6540652060b4605250b140b1b031
private theorem box19941_26_gram298_checked : box19941_26_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram296_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram298_run (by decide +kernel)

def box19941_26_gram296 : Tree 12 := .split 38 0x637561b461526532b6a1b6716375a65361526532637561b46532b6716375653264b163756532637565326375653275b1632075ba71bab6a7a5b4a1b4a653605254b1a3b150b140b1b051b731 3 11 (-112569624499099) box19941_26_gram297 box19941_26_gram298
private theorem box19941_26_gram296_checked : box19941_26_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram294_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram296_run box19941_26_gram296_left_eq box19941_26_gram296_right_eq box19941_26_gram297_checked box19941_26_gram298_checked

def box19941_26_gram294 : Tree 12 := .split 14 0x6175615265326320605250b1b073a051703175ba71baa5b4a1b454b1 1 11 (78614691540390) box19941_26_gram295 box19941_26_gram296
private theorem box19941_26_gram294_checked : box19941_26_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram288_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram294_run box19941_26_gram294_left_eq box19941_26_gram294_right_eq box19941_26_gram295_checked box19941_26_gram296_checked

def box19941_26_gram288 : Tree 12 := .split 10 0x653265206320605250b1b073708187b381b3b731 4 11 (61637225061036) box19941_26_gram289 box19941_26_gram294
private theorem box19941_26_gram288_checked : box19941_26_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram287_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram288_run box19941_26_gram288_left_eq box19941_26_gram288_right_eq box19941_26_gram289_checked box19941_26_gram294_checked

private def box19941_26_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_26_gram299_run0 : Option (Grid 12) := box19941_26_gram299_run0Rows.map Grid.ofRows
private theorem box19941_26_gram299_run0_eq : (box19941_26_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_26_gram299_run0 := by decide +kernel

private theorem box19941_26_gram299_run : box19941_26_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_26_gram299_run0 :=
  box19941_26_gram299_run0_eq

def box19941_26_gram299 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_26_gram299_checked : box19941_26_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram299_run (by decide +kernel)

def box19941_26_gram287 : Tree 12 := .split 1 0xb251 3 11 (-106910469005981) box19941_26_gram288 box19941_26_gram299
theorem box19941_26_gram287_checked : box19941_26_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram287_run box19941_26_gram287_left_eq box19941_26_gram287_right_eq box19941_26_gram288_checked box19941_26_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
