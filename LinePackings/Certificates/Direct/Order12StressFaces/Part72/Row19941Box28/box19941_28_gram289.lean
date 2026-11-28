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
private def box19941_28_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram288_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram289_run0 : Option (Grid 12) := box19941_28_gram289_run0Rows.map Grid.ofRows
private theorem box19941_28_gram289_run0_eq : (box19941_28_gram288_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram289_run0 := by decide +kernel

private theorem box19941_28_gram289_run : box19941_28_gram288_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram289_run0 :=
  box19941_28_gram289_run0_eq

private def box19941_28_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram289_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram289_left : Option (Grid 12) := box19941_28_gram289_leftRows.map Grid.ofRows
private theorem box19941_28_gram289_left_eq : splitChild? row19941Orientation.signs box19941_28_gram289_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram289_left := by decide +kernel

private def box19941_28_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram289_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram289_right : Option (Grid 12) := box19941_28_gram289_rightRows.map Grid.ofRows
private theorem box19941_28_gram289_right_eq : splitChild? row19941Orientation.signs box19941_28_gram289_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram289_right := by decide +kernel

private def box19941_28_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram289_left.bind (run row19941Orientation.signs 12 0x6532632060526520605250b16571b073708187b381b3b731))).map Grid.toRows)
private def box19941_28_gram290_run0 : Option (Grid 12) := box19941_28_gram290_run0Rows.map Grid.ofRows
private theorem box19941_28_gram290_run0_eq : (box19941_28_gram289_left.bind (run row19941Orientation.signs 12 0x6532632060526520605250b16571b073708187b381b3b731)) = box19941_28_gram290_run0 := by decide +kernel

private theorem box19941_28_gram290_run : box19941_28_gram289_left.bind (run row19941Orientation.signs 12 0x6532632060526520605250b16571b073708187b381b3b731) = box19941_28_gram290_run0 :=
  box19941_28_gram290_run0_eq

private def box19941_28_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram290_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram290_left : Option (Grid 12) := box19941_28_gram290_leftRows.map Grid.ofRows
private theorem box19941_28_gram290_left_eq : splitChild? row19941Orientation.signs box19941_28_gram290_run0 0 0 4 11 (62597051295646) false = box19941_28_gram290_left := by decide +kernel

private def box19941_28_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram290_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram290_right : Option (Grid 12) := box19941_28_gram290_rightRows.map Grid.ofRows
private theorem box19941_28_gram290_right_eq : splitChild? row19941Orientation.signs box19941_28_gram290_run0 0 0 4 11 (62597051295646) true = box19941_28_gram290_right := by decide +kernel

private theorem box19941_28_gram291_run : box19941_28_gram290_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram290_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram290_left

private def box19941_28_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram290_left 0 0 1 11 (79506395814114) false).map Grid.toRows)
private def box19941_28_gram291_left : Option (Grid 12) := box19941_28_gram291_leftRows.map Grid.ofRows
private theorem box19941_28_gram291_left_eq : splitChild? row19941Orientation.signs box19941_28_gram290_left 0 0 1 11 (79506395814114) false = box19941_28_gram291_left := by decide +kernel

private def box19941_28_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram290_left 0 0 1 11 (79506395814114) true).map Grid.toRows)
private def box19941_28_gram291_right : Option (Grid 12) := box19941_28_gram291_rightRows.map Grid.ofRows
private theorem box19941_28_gram291_right_eq : splitChild? row19941Orientation.signs box19941_28_gram290_left 0 0 1 11 (79506395814114) true = box19941_28_gram291_right := by decide +kernel

private def box19941_28_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram291_left.bind (run row19941Orientation.signs 19 0xa051605250b140b1b671b0736152653270b1632071baa1b4b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_28_gram292_run0 : Option (Grid 12) := box19941_28_gram292_run0Rows.map Grid.ofRows
private theorem box19941_28_gram292_run0_eq : (box19941_28_gram291_left.bind (run row19941Orientation.signs 19 0xa051605250b140b1b671b0736152653270b1632071baa1b4b652605254b150b1b251b051b731)) = box19941_28_gram292_run0 := by decide +kernel

private theorem box19941_28_gram292_run : box19941_28_gram291_left.bind (run row19941Orientation.signs 19 0xa051605250b140b1b671b0736152653270b1632071baa1b4b652605254b150b1b251b051b731) = box19941_28_gram292_run0 :=
  box19941_28_gram292_run0_eq

private def box19941_28_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram292_run0 0 0 3 11 (-113325084851053) false).map Grid.toRows)
private def box19941_28_gram292_left : Option (Grid 12) := box19941_28_gram292_leftRows.map Grid.ofRows
private theorem box19941_28_gram292_left_eq : splitChild? row19941Orientation.signs box19941_28_gram292_run0 0 0 3 11 (-113325084851053) false = box19941_28_gram292_left := by decide +kernel

private def box19941_28_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram292_run0 0 0 3 11 (-113325084851053) true).map Grid.toRows)
private def box19941_28_gram292_right : Option (Grid 12) := box19941_28_gram292_rightRows.map Grid.ofRows
private theorem box19941_28_gram292_right_eq : splitChild? row19941Orientation.signs box19941_28_gram292_run0 0 0 3 11 (-113325084851053) true = box19941_28_gram292_right := by decide +kernel

private def box19941_28_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram292_left.bind (run row19941Orientation.signs 27 0x6520651061b460b450b4b064b65460526532b671635164b061b0b6a0a630a0b460b460526532a3b150b140b1b671b731b03164b06320))).map Grid.toRows)
private def box19941_28_gram293_run0 : Option (Grid 12) := box19941_28_gram293_run0Rows.map Grid.ofRows
private theorem box19941_28_gram293_run0_eq : (box19941_28_gram292_left.bind (run row19941Orientation.signs 27 0x6520651061b460b450b4b064b65460526532b671635164b061b0b6a0a630a0b460b460526532a3b150b140b1b671b731b03164b06320)) = box19941_28_gram293_run0 := by decide +kernel

private theorem box19941_28_gram293_run : box19941_28_gram292_left.bind (run row19941Orientation.signs 27 0x6520651061b460b450b4b064b65460526532b671635164b061b0b6a0a630a0b460b460526532a3b150b140b1b671b731b03164b06320) = box19941_28_gram293_run0 :=
  box19941_28_gram293_run0_eq

def box19941_28_gram293 : Tree 12 := .close 27 0x6520651061b460b450b4b064b65460526532b671635164b061b0b6a0a630a0b460b460526532a3b150b140b1b671b731b03164b06320
private theorem box19941_28_gram293_checked : box19941_28_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram292_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram293_run (by decide +kernel)

private def box19941_28_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram292_right.bind (run row19941Orientation.signs 15 0x6540653065206320531060b46052653250b140b1b671b03164b0b7306320))).map Grid.toRows)
private def box19941_28_gram294_run0 : Option (Grid 12) := box19941_28_gram294_run0Rows.map Grid.ofRows
private theorem box19941_28_gram294_run0_eq : (box19941_28_gram292_right.bind (run row19941Orientation.signs 15 0x6540653065206320531060b46052653250b140b1b671b03164b0b7306320)) = box19941_28_gram294_run0 := by decide +kernel

private theorem box19941_28_gram294_run : box19941_28_gram292_right.bind (run row19941Orientation.signs 15 0x6540653065206320531060b46052653250b140b1b671b03164b0b7306320) = box19941_28_gram294_run0 :=
  box19941_28_gram294_run0_eq

def box19941_28_gram294 : Tree 12 := .close 15 0x6540653065206320531060b46052653250b140b1b671b03164b0b7306320
private theorem box19941_28_gram294_checked : box19941_28_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram292_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram294_run (by decide +kernel)

def box19941_28_gram292 : Tree 12 := .split 19 0xa051605250b140b1b671b0736152653270b1632071baa1b4b652605254b150b1b251b051b731 3 11 (-113325084851053) box19941_28_gram293 box19941_28_gram294
private theorem box19941_28_gram292_checked : box19941_28_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram291_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram292_run box19941_28_gram292_left_eq box19941_28_gram292_right_eq box19941_28_gram293_checked box19941_28_gram294_checked

private def box19941_28_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram291_right.bind (run row19941Orientation.signs 25 0x60b4605264b1a3b150b140b1b6714351a05184b0612071baa5b4a1b470b3b073b652605254b170b150b140b1b251b051b731))).map Grid.toRows)
private def box19941_28_gram295_run0 : Option (Grid 12) := box19941_28_gram295_run0Rows.map Grid.ofRows
private theorem box19941_28_gram295_run0_eq : (box19941_28_gram291_right.bind (run row19941Orientation.signs 25 0x60b4605264b1a3b150b140b1b6714351a05184b0612071baa5b4a1b470b3b073b652605254b170b150b140b1b251b051b731)) = box19941_28_gram295_run0 := by decide +kernel

private theorem box19941_28_gram295_run : box19941_28_gram291_right.bind (run row19941Orientation.signs 25 0x60b4605264b1a3b150b140b1b6714351a05184b0612071baa5b4a1b470b3b073b652605254b170b150b140b1b251b051b731) = box19941_28_gram295_run0 :=
  box19941_28_gram295_run0_eq

private def box19941_28_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram295_run0 0 0 3 11 (-113325084851053) false).map Grid.toRows)
private def box19941_28_gram295_left : Option (Grid 12) := box19941_28_gram295_leftRows.map Grid.ofRows
private theorem box19941_28_gram295_left_eq : splitChild? row19941Orientation.signs box19941_28_gram295_run0 0 0 3 11 (-113325084851053) false = box19941_28_gram295_left := by decide +kernel

private def box19941_28_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram295_run0 0 0 3 11 (-113325084851053) true).map Grid.toRows)
private def box19941_28_gram295_right : Option (Grid 12) := box19941_28_gram295_rightRows.map Grid.ofRows
private theorem box19941_28_gram295_right_eq : splitChild? row19941Orientation.signs box19941_28_gram295_run0 0 0 3 11 (-113325084851053) true = box19941_28_gram295_right := by decide +kernel

private def box19941_28_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram295_left.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b9402130632061203210b6a7907660b491848173807321536052653250b140b19781b6715341904184b064b0a63063206120321043ba71ba60b4918487b381b370b3b073b671b731))).map Grid.toRows)
private def box19941_28_gram296_run0 : Option (Grid 12) := box19941_28_gram296_run0Rows.map Grid.ofRows
private theorem box19941_28_gram296_run0_eq : (box19941_28_gram295_left.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b9402130632061203210b6a7907660b491848173807321536052653250b140b19781b6715341904184b064b0a63063206120321043ba71ba60b4918487b381b370b3b073b671b731)) = box19941_28_gram296_run0 := by decide +kernel

private def box19941_28_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram296_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b940213063206120))).map Grid.toRows)
private def box19941_28_gram296_run32 : Option (Grid 12) := box19941_28_gram296_run32Rows.map Grid.ofRows
private theorem box19941_28_gram296_run32_eq : (box19941_28_gram296_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b940213063206120)) = box19941_28_gram296_run32 := by decide +kernel

private def box19941_28_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram296_run32.bind (run row19941Orientation.signs 7 0x31909130931093b891b490849062))).map Grid.toRows)
private def box19941_28_gram296_run64 : Option (Grid 12) := box19941_28_gram296_run64Rows.map Grid.ofRows
private theorem box19941_28_gram296_run64_eq : (box19941_28_gram296_run32.bind (run row19941Orientation.signs 7 0x31909130931093b891b490849062)) = box19941_28_gram296_run64 := by decide +kernel

private theorem box19941_28_gram296_run : box19941_28_gram295_left.bind (run row19941Orientation.signs 71 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b9402130632061203210b6a7907660b491848173807321536052653250b140b19781b6715341904184b064b0a63063206120321043ba71ba60b4918487b381b370b3b073b671b731) = box19941_28_gram296_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b9402130632061203210b6a7907660b491848173807321536052653250b140b19781b6715341904184b064b0a63063206120321043ba71ba60b4918487b381b370b3b073b671b731 box19941_28_gram296_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b940213063206120 box19941_28_gram296_run32_eq (box19941_28_gram296_run64_eq))

def box19941_28_gram296 : Tree 12 := .close 71 0x31909130931093b891b49084906292b18490b980b940b26560b4215390626052653292b190b1b671b9806180213032109076b26560b4869491849781b671b251904184b064b0b9402130632061203210b6a7907660b491848173807321536052653250b140b19781b6715341904184b064b0a63063206120321043ba71ba60b4918487b381b370b3b073b671b731
private theorem box19941_28_gram296_checked : box19941_28_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram295_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram296_run (by decide +kernel)

private def box19941_28_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram295_right.bind (run row19941Orientation.signs 32 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a63063203210907661b4a0b460b48694918484b380b3817321536052653243b150b140b19781b67153419041b03164b0612043bab6a760b4918487b381b3b073a6306320))).map Grid.toRows)
private def box19941_28_gram297_run0 : Option (Grid 12) := box19941_28_gram297_run0Rows.map Grid.ofRows
private theorem box19941_28_gram297_run0_eq : (box19941_28_gram295_right.bind (run row19941Orientation.signs 32 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a63063203210907661b4a0b460b48694918484b380b3817321536052653243b150b140b19781b67153419041b03164b0612043bab6a760b4918487b381b3b073a6306320)) = box19941_28_gram297_run0 := by decide +kernel

private def box19941_28_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram297_run0.bind (run row19941Orientation.signs 17 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a6306320))).map Grid.toRows)
private def box19941_28_gram297_run32 : Option (Grid 12) := box19941_28_gram297_run32Rows.map Grid.ofRows
private theorem box19941_28_gram297_run32_eq : (box19941_28_gram297_run0.bind (run row19941Orientation.signs 17 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a6306320)) = box19941_28_gram297_run32 := by decide +kernel

private theorem box19941_28_gram297_run : box19941_28_gram295_right.bind (run row19941Orientation.signs 49 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a63063203210907661b4a0b460b48694918484b380b3817321536052653243b150b140b19781b67153419041b03164b0612043bab6a760b4918487b381b3b073a6306320) = box19941_28_gram297_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a63063203210907661b4a0b460b48694918484b380b3817321536052653243b150b140b19781b67153419041b03164b0612043bab6a760b4918487b381b3b073a6306320 box19941_28_gram297_run0_eq (box19941_28_gram297_run32_eq)

def box19941_28_gram297 : Tree 12 := .close 49 0x806486b3b65360526532b691534184b064b063b061b0b6a0b980b680b940a63063203210907661b4a0b460b48694918484b380b3817321536052653243b150b140b19781b67153419041b03164b0612043bab6a760b4918487b381b3b073a6306320
private theorem box19941_28_gram297_checked : box19941_28_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram295_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram297_run (by decide +kernel)

def box19941_28_gram295 : Tree 12 := .split 25 0x60b4605264b1a3b150b140b1b6714351a05184b0612071baa5b4a1b470b3b073b652605254b170b150b140b1b251b051b731 3 11 (-113325084851053) box19941_28_gram296 box19941_28_gram297
private theorem box19941_28_gram295_checked : box19941_28_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram291_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram295_run box19941_28_gram295_left_eq box19941_28_gram295_right_eq box19941_28_gram296_checked box19941_28_gram297_checked

def box19941_28_gram291 : Tree 12 := .split 0 0x0 1 11 (79506395814114) box19941_28_gram292 box19941_28_gram295
private theorem box19941_28_gram291_checked : box19941_28_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram291_run box19941_28_gram291_left_eq box19941_28_gram291_right_eq box19941_28_gram292_checked box19941_28_gram295_checked

private def box19941_28_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram290_right.bind (run row19941Orientation.signs 6 0x61206052b073703171baa1b4))).map Grid.toRows)
private def box19941_28_gram298_run0 : Option (Grid 12) := box19941_28_gram298_run0Rows.map Grid.ofRows
private theorem box19941_28_gram298_run0_eq : (box19941_28_gram290_right.bind (run row19941Orientation.signs 6 0x61206052b073703171baa1b4)) = box19941_28_gram298_run0 := by decide +kernel

private theorem box19941_28_gram298_run : box19941_28_gram290_right.bind (run row19941Orientation.signs 6 0x61206052b073703171baa1b4) = box19941_28_gram298_run0 :=
  box19941_28_gram298_run0_eq

private def box19941_28_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram298_run0 0 0 4 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram298_left : Option (Grid 12) := box19941_28_gram298_leftRows.map Grid.ofRows
private theorem box19941_28_gram298_left_eq : splitChild? row19941Orientation.signs box19941_28_gram298_run0 0 0 4 11 (68233499468469) false = box19941_28_gram298_left := by decide +kernel

private def box19941_28_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram298_run0 0 0 4 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram298_right : Option (Grid 12) := box19941_28_gram298_rightRows.map Grid.ofRows
private theorem box19941_28_gram298_right_eq : splitChild? row19941Orientation.signs box19941_28_gram298_run0 0 0 4 11 (68233499468469) true = box19941_28_gram298_right := by decide +kernel

private def box19941_28_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram298_left.bind (run row19941Orientation.signs 6 0xb6a7a671703143ba71baa1b4))).map Grid.toRows)
private def box19941_28_gram299_run0 : Option (Grid 12) := box19941_28_gram299_run0Rows.map Grid.ofRows
private theorem box19941_28_gram299_run0_eq : (box19941_28_gram298_left.bind (run row19941Orientation.signs 6 0xb6a7a671703143ba71baa1b4)) = box19941_28_gram299_run0 := by decide +kernel

private theorem box19941_28_gram299_run : box19941_28_gram298_left.bind (run row19941Orientation.signs 6 0xb6a7a671703143ba71baa1b4) = box19941_28_gram299_run0 :=
  box19941_28_gram299_run0_eq

private def box19941_28_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram299_run0 0 0 1 11 (79506395814114) false).map Grid.toRows)
private def box19941_28_gram299_left : Option (Grid 12) := box19941_28_gram299_leftRows.map Grid.ofRows
private theorem box19941_28_gram299_left_eq : splitChild? row19941Orientation.signs box19941_28_gram299_run0 0 0 1 11 (79506395814114) false = box19941_28_gram299_left := by decide +kernel

private def box19941_28_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram299_run0 0 0 1 11 (79506395814114) true).map Grid.toRows)
private def box19941_28_gram299_right : Option (Grid 12) := box19941_28_gram299_rightRows.map Grid.ofRows
private theorem box19941_28_gram299_right_eq : splitChild? row19941Orientation.signs box19941_28_gram299_run0 0 0 1 11 (79506395814114) true = box19941_28_gram299_right := by decide +kernel

private def box19941_28_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram299_left.bind (run row19941Orientation.signs 32 0xb460b63063203210b6a760b421536052653253b150b140b1b6715341b03164b06370b730a6306120a0b460b4b04343b1b67164b0637043baa3b14351a051703171baa1b4605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_28_gram300_run0 : Option (Grid 12) := box19941_28_gram300_run0Rows.map Grid.ofRows
private theorem box19941_28_gram300_run0_eq : (box19941_28_gram299_left.bind (run row19941Orientation.signs 32 0xb460b63063203210b6a760b421536052653253b150b140b1b6715341b03164b06370b730a6306120a0b460b4b04343b1b67164b0637043baa3b14351a051703171baa1b4605254b150b140b1b051b731)) = box19941_28_gram300_run0 := by decide +kernel

private def box19941_28_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram300_run0.bind (run row19941Orientation.signs 8 0xb460b63063203210b6a760b421536052))).map Grid.toRows)
private def box19941_28_gram300_run32 : Option (Grid 12) := box19941_28_gram300_run32Rows.map Grid.ofRows
private theorem box19941_28_gram300_run32_eq : (box19941_28_gram300_run0.bind (run row19941Orientation.signs 8 0xb460b63063203210b6a760b421536052)) = box19941_28_gram300_run32 := by decide +kernel

private theorem box19941_28_gram300_run : box19941_28_gram299_left.bind (run row19941Orientation.signs 40 0xb460b63063203210b6a760b421536052653253b150b140b1b6715341b03164b06370b730a6306120a0b460b4b04343b1b67164b0637043baa3b14351a051703171baa1b4605254b150b140b1b051b731) = box19941_28_gram300_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb460b63063203210b6a760b421536052653253b150b140b1b6715341b03164b06370b730a6306120a0b460b4b04343b1b67164b0637043baa3b14351a051703171baa1b4605254b150b140b1b051b731 box19941_28_gram300_run0_eq (box19941_28_gram300_run32_eq)

def box19941_28_gram300 : Tree 12 := .close 40 0xb460b63063203210b6a760b421536052653253b150b140b1b6715341b03164b06370b730a6306120a0b460b4b04343b1b67164b0637043baa3b14351a051703171baa1b4605254b150b140b1b051b731
private theorem box19941_28_gram300_checked : box19941_28_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram299_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram300_run (by decide +kernel)

private def box19941_28_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram299_right.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a630213061203210b6a76375a3b461b460b4a65321536532a3b143a1b6714351a0515341703164b06370612075ba71baa5b4a1b460b4605264b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_28_gram301_run0 : Option (Grid 12) := box19941_28_gram301_run0Rows.map Grid.ofRows
private theorem box19941_28_gram301_run0_eq : (box19941_28_gram299_right.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a630213061203210b6a76375a3b461b460b4a65321536532a3b143a1b6714351a0515341703164b06370612075ba71baa5b4a1b460b4605264b154b150b140b1b671b051b731)) = box19941_28_gram301_run0 := by decide +kernel

private def box19941_28_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram301_run0.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a63021306120))).map Grid.toRows)
private def box19941_28_gram301_run32 : Option (Grid 12) := box19941_28_gram301_run32Rows.map Grid.ofRows
private theorem box19941_28_gram301_run32_eq : (box19941_28_gram301_run0.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a63021306120)) = box19941_28_gram301_run32 := by decide +kernel

private def box19941_28_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram301_run32.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1))).map Grid.toRows)
private def box19941_28_gram301_run64 : Option (Grid 12) := box19941_28_gram301_run64Rows.map Grid.ofRows
private theorem box19941_28_gram301_run64_eq : (box19941_28_gram301_run32.bind (run row19941Orientation.signs 32 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1)) = box19941_28_gram301_run64 := by decide +kernel

private def box19941_28_gram301_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram301_run64.bind (run row19941Orientation.signs 6 0xb6535362653265b1b6a15361))).map Grid.toRows)
private def box19941_28_gram301_run96 : Option (Grid 12) := box19941_28_gram301_run96Rows.map Grid.ofRows
private theorem box19941_28_gram301_run96_eq : (box19941_28_gram301_run64.bind (run row19941Orientation.signs 6 0xb6535362653265b1b6a15361)) = box19941_28_gram301_run96 := by decide +kernel

private theorem box19941_28_gram301_run : box19941_28_gram299_right.bind (run row19941Orientation.signs 102 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a630213061203210b6a76375a3b461b460b4a65321536532a3b143a1b6714351a0515341703164b06370612075ba71baa5b4a1b460b4605264b154b150b140b1b671b051b731) = box19941_28_gram301_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a630213061203210b6a76375a3b461b460b4a65321536532a3b143a1b6714351a0515341703164b06370612075ba71baa5b4a1b460b4605264b154b150b140b1b671b051b731 box19941_28_gram301_run0_eq (run_from_eq row19941Orientation.signs 32 38 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a63021306120 box19941_28_gram301_run32_eq (run_from_eq row19941Orientation.signs 32 6 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1 box19941_28_gram301_run64_eq (box19941_28_gram301_run96_eq)))

def box19941_28_gram301 : Tree 12 := .close 102 0xb6535362653265b1b6a1536163b061b032a0b630a07661b460b4b654a654b054a263b063a253536250626532a6b164b1b6a1a05163b06130321021b5b26561b460b4b654b0545062653264b1b6a163a06370b63061303210a675637561b460b4b654a263653264b1637021303210b6a7a67561b460b421536152653264b1b671a34153416370a630213061203210b6a76375a3b461b460b4a65321536532a3b143a1b6714351a0515341703164b06370612075ba71baa5b4a1b460b4605264b154b150b140b1b671b051b731
private theorem box19941_28_gram301_checked : box19941_28_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram299_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram301_run (by decide +kernel)

def box19941_28_gram299 : Tree 12 := .split 6 0xb6a7a671703143ba71baa1b4 1 11 (79506395814114) box19941_28_gram300 box19941_28_gram301
private theorem box19941_28_gram299_checked : box19941_28_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram298_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram299_run box19941_28_gram299_left_eq box19941_28_gram299_right_eq box19941_28_gram300_checked box19941_28_gram301_checked

private def box19941_28_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram298_right.bind (run row19941Orientation.signs 11 0x615265326370b6a7a671703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_28_gram302_run0 : Option (Grid 12) := box19941_28_gram302_run0Rows.map Grid.ofRows
private theorem box19941_28_gram302_run0_eq : (box19941_28_gram298_right.bind (run row19941Orientation.signs 11 0x615265326370b6a7a671703175ba71baa5b4a1b454b1)) = box19941_28_gram302_run0 := by decide +kernel

private theorem box19941_28_gram302_run : box19941_28_gram298_right.bind (run row19941Orientation.signs 11 0x615265326370b6a7a671703175ba71baa5b4a1b454b1) = box19941_28_gram302_run0 :=
  box19941_28_gram302_run0_eq

private def box19941_28_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram302_run0 0 0 1 11 (79506395814114) false).map Grid.toRows)
private def box19941_28_gram302_left : Option (Grid 12) := box19941_28_gram302_leftRows.map Grid.ofRows
private theorem box19941_28_gram302_left_eq : splitChild? row19941Orientation.signs box19941_28_gram302_run0 0 0 1 11 (79506395814114) false = box19941_28_gram302_left := by decide +kernel

private def box19941_28_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram302_run0 0 0 1 11 (79506395814114) true).map Grid.toRows)
private def box19941_28_gram302_right : Option (Grid 12) := box19941_28_gram302_rightRows.map Grid.ofRows
private theorem box19941_28_gram302_right_eq : splitChild? row19941Orientation.signs box19941_28_gram302_run0 0 0 1 11 (79506395814114) true = box19941_28_gram302_right := by decide +kernel

private def box19941_28_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram302_left.bind (run row19941Orientation.signs 27 0xa571756171ba65a761a7a6756175b754a6536152653275b174b175a1637071baa5b4a1b460b4605254b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_28_gram303_run0 : Option (Grid 12) := box19941_28_gram303_run0Rows.map Grid.ofRows
private theorem box19941_28_gram303_run0_eq : (box19941_28_gram302_left.bind (run row19941Orientation.signs 27 0xa571756171ba65a761a7a6756175b754a6536152653275b174b175a1637071baa5b4a1b460b4605254b1a3b150b140b1b671b051b731)) = box19941_28_gram303_run0 := by decide +kernel

private theorem box19941_28_gram303_run : box19941_28_gram302_left.bind (run row19941Orientation.signs 27 0xa571756171ba65a761a7a6756175b754a6536152653275b174b175a1637071baa5b4a1b460b4605254b1a3b150b140b1b671b051b731) = box19941_28_gram303_run0 :=
  box19941_28_gram303_run0_eq

def box19941_28_gram303 : Tree 12 := .close 27 0xa571756171ba65a761a7a6756175b754a6536152653275b174b175a1637071baa5b4a1b460b4605254b1a3b150b140b1b671b051b731
private theorem box19941_28_gram303_checked : box19941_28_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram302_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram303_run (by decide +kernel)

private def box19941_28_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram302_right.bind (run row19941Orientation.signs 23 0xb6a1b671a67161a7a6756175a6536152653275b1a3b1b7a175a1637071baa1b460b46052a5b150b140b1b671b731))).map Grid.toRows)
private def box19941_28_gram304_run0 : Option (Grid 12) := box19941_28_gram304_run0Rows.map Grid.ofRows
private theorem box19941_28_gram304_run0_eq : (box19941_28_gram302_right.bind (run row19941Orientation.signs 23 0xb6a1b671a67161a7a6756175a6536152653275b1a3b1b7a175a1637071baa1b460b46052a5b150b140b1b671b731)) = box19941_28_gram304_run0 := by decide +kernel

private theorem box19941_28_gram304_run : box19941_28_gram302_right.bind (run row19941Orientation.signs 23 0xb6a1b671a67161a7a6756175a6536152653275b1a3b1b7a175a1637071baa1b460b46052a5b150b140b1b671b731) = box19941_28_gram304_run0 :=
  box19941_28_gram304_run0_eq

def box19941_28_gram304 : Tree 12 := .close 23 0xb6a1b671a67161a7a6756175a6536152653275b1a3b1b7a175a1637071baa1b460b46052a5b150b140b1b671b731
private theorem box19941_28_gram304_checked : box19941_28_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram302_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram304_run (by decide +kernel)

def box19941_28_gram302 : Tree 12 := .split 11 0x615265326370b6a7a671703175ba71baa5b4a1b454b1 1 11 (79506395814114) box19941_28_gram303 box19941_28_gram304
private theorem box19941_28_gram302_checked : box19941_28_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram298_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram302_run box19941_28_gram302_left_eq box19941_28_gram302_right_eq box19941_28_gram303_checked box19941_28_gram304_checked

def box19941_28_gram298 : Tree 12 := .split 6 0x61206052b073703171baa1b4 4 11 (68233499468469) box19941_28_gram299 box19941_28_gram302
private theorem box19941_28_gram298_checked : box19941_28_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram290_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram298_run box19941_28_gram298_left_eq box19941_28_gram298_right_eq box19941_28_gram299_checked box19941_28_gram302_checked

def box19941_28_gram290 : Tree 12 := .split 12 0x6532632060526520605250b16571b073708187b381b3b731 4 11 (62597051295646) box19941_28_gram291 box19941_28_gram298
private theorem box19941_28_gram290_checked : box19941_28_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram289_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram290_run box19941_28_gram290_left_eq box19941_28_gram290_right_eq box19941_28_gram291_checked box19941_28_gram298_checked

private def box19941_28_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram289_right.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_28_gram305_run0 : Option (Grid 12) := box19941_28_gram305_run0Rows.map Grid.ofRows
private theorem box19941_28_gram305_run0_eq : (box19941_28_gram289_right.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_28_gram305_run0 := by decide +kernel

private theorem box19941_28_gram305_run : box19941_28_gram289_right.bind (run row19941Orientation.signs 1 0x43ba) = box19941_28_gram305_run0 :=
  box19941_28_gram305_run0_eq

private def box19941_28_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram305_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram305_left : Option (Grid 12) := box19941_28_gram305_leftRows.map Grid.ofRows
private theorem box19941_28_gram305_left_eq : splitChild? row19941Orientation.signs box19941_28_gram305_run0 0 0 4 11 (62597051295646) false = box19941_28_gram305_left := by decide +kernel

private def box19941_28_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram305_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram305_right : Option (Grid 12) := box19941_28_gram305_rightRows.map Grid.ofRows
private theorem box19941_28_gram305_right_eq : splitChild? row19941Orientation.signs box19941_28_gram305_run0 0 0 4 11 (62597051295646) true = box19941_28_gram305_right := by decide +kernel

private def box19941_28_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram305_left.bind (run row19941Orientation.signs 4 0x543154b354b143b1))).map Grid.toRows)
private def box19941_28_gram306_run0 : Option (Grid 12) := box19941_28_gram306_run0Rows.map Grid.ofRows
private theorem box19941_28_gram306_run0_eq : (box19941_28_gram305_left.bind (run row19941Orientation.signs 4 0x543154b354b143b1)) = box19941_28_gram306_run0 := by decide +kernel

private theorem box19941_28_gram306_run : box19941_28_gram305_left.bind (run row19941Orientation.signs 4 0x543154b354b143b1) = box19941_28_gram306_run0 :=
  box19941_28_gram306_run0_eq

def box19941_28_gram306 : Tree 12 := .close 4 0x543154b354b143b1
private theorem box19941_28_gram306_checked : box19941_28_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram305_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram306_run (by decide +kernel)

private def box19941_28_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram305_right.bind (run row19941Orientation.signs 5 0x543154b343b143ba54b1))).map Grid.toRows)
private def box19941_28_gram307_run0 : Option (Grid 12) := box19941_28_gram307_run0Rows.map Grid.ofRows
private theorem box19941_28_gram307_run0_eq : (box19941_28_gram305_right.bind (run row19941Orientation.signs 5 0x543154b343b143ba54b1)) = box19941_28_gram307_run0 := by decide +kernel

private theorem box19941_28_gram307_run : box19941_28_gram305_right.bind (run row19941Orientation.signs 5 0x543154b343b143ba54b1) = box19941_28_gram307_run0 :=
  box19941_28_gram307_run0_eq

def box19941_28_gram307 : Tree 12 := .close 5 0x543154b343b143ba54b1
private theorem box19941_28_gram307_checked : box19941_28_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram305_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram307_run (by decide +kernel)

def box19941_28_gram305 : Tree 12 := .split 1 0x43ba 4 11 (62597051295646) box19941_28_gram306 box19941_28_gram307
private theorem box19941_28_gram305_checked : box19941_28_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram289_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram305_run box19941_28_gram305_left_eq box19941_28_gram305_right_eq box19941_28_gram306_checked box19941_28_gram307_checked

def box19941_28_gram289 : Tree 12 := .split 1 0xb051 3 11 (-107688636678230) box19941_28_gram290 box19941_28_gram305
theorem box19941_28_gram289_checked : box19941_28_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram288_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram289_run box19941_28_gram289_left_eq box19941_28_gram289_right_eq box19941_28_gram290_checked box19941_28_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
