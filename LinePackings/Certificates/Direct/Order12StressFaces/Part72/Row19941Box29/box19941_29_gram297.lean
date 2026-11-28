module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram296_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_29_gram297_run0 : Option (Grid 12) := box19941_29_gram297_run0Rows.map Grid.ofRows
private theorem box19941_29_gram297_run0_eq : (box19941_29_gram296_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_29_gram297_run0 := by decide +kernel

private theorem box19941_29_gram297_run : box19941_29_gram296_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_29_gram297_run0 :=
  box19941_29_gram297_run0_eq

private def box19941_29_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram297_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram297_left : Option (Grid 12) := box19941_29_gram297_leftRows.map Grid.ofRows
private theorem box19941_29_gram297_left_eq : splitChild? row19941Orientation.signs box19941_29_gram297_run0 0 0 1 11 (85577842500922) false = box19941_29_gram297_left := by decide +kernel

private def box19941_29_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram297_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram297_right : Option (Grid 12) := box19941_29_gram297_rightRows.map Grid.ofRows
private theorem box19941_29_gram297_right_eq : splitChild? row19941Orientation.signs box19941_29_gram297_run0 0 0 1 11 (85577842500922) true = box19941_29_gram297_right := by decide +kernel

private def box19941_29_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram297_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_29_gram298_run0 : Option (Grid 12) := box19941_29_gram298_run0Rows.map Grid.ofRows
private theorem box19941_29_gram298_run0_eq : (box19941_29_gram297_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b4a1b454b1b251b051)) = box19941_29_gram298_run0 := by decide +kernel

private theorem box19941_29_gram298_run : box19941_29_gram297_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b4a1b454b1b251b051) = box19941_29_gram298_run0 :=
  box19941_29_gram298_run0_eq

private def box19941_29_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram298_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram298_left : Option (Grid 12) := box19941_29_gram298_leftRows.map Grid.ofRows
private theorem box19941_29_gram298_left_eq : splitChild? row19941Orientation.signs box19941_29_gram298_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram298_left := by decide +kernel

private def box19941_29_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram298_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram298_right : Option (Grid 12) := box19941_29_gram298_rightRows.map Grid.ofRows
private theorem box19941_29_gram298_right_eq : splitChild? row19941Orientation.signs box19941_29_gram298_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram298_right := by decide +kernel

private def box19941_29_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram298_left.bind (run row19941Orientation.signs 29 0x2153b652605265322130652063206052603250b1657161203210b073615321536052708153415041403143ba93b8a8b387b3a1b381b3b671b731))).map Grid.toRows)
private def box19941_29_gram299_run0 : Option (Grid 12) := box19941_29_gram299_run0Rows.map Grid.ofRows
private theorem box19941_29_gram299_run0_eq : (box19941_29_gram298_left.bind (run row19941Orientation.signs 29 0x2153b652605265322130652063206052603250b1657161203210b073615321536052708153415041403143ba93b8a8b387b3a1b381b3b671b731)) = box19941_29_gram299_run0 := by decide +kernel

private theorem box19941_29_gram299_run : box19941_29_gram298_left.bind (run row19941Orientation.signs 29 0x2153b652605265322130652063206052603250b1657161203210b073615321536052708153415041403143ba93b8a8b387b3a1b381b3b671b731) = box19941_29_gram299_run0 :=
  box19941_29_gram299_run0_eq

private def box19941_29_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram299_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram299_left : Option (Grid 12) := box19941_29_gram299_leftRows.map Grid.ofRows
private theorem box19941_29_gram299_left_eq : splitChild? row19941Orientation.signs box19941_29_gram299_run0 0 0 4 11 (40577268231256) false = box19941_29_gram299_left := by decide +kernel

private def box19941_29_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram299_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram299_right : Option (Grid 12) := box19941_29_gram299_rightRows.map Grid.ofRows
private theorem box19941_29_gram299_right_eq : splitChild? row19941Orientation.signs box19941_29_gram299_run0 0 0 4 11 (40577268231256) true = box19941_29_gram299_right := by decide +kernel

private def box19941_29_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram299_left.bind (run row19941Orientation.signs 32 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3b7a380a3975321539543b043a0436052a67143519541a341534150415431a0314031612043baa3b4a1b460b49184653254b1b67184b064b02130632061203210))).map Grid.toRows)
private def box19941_29_gram300_run0 : Option (Grid 12) := box19941_29_gram300_run0Rows.map Grid.ofRows
private theorem box19941_29_gram300_run0_eq : (box19941_29_gram299_left.bind (run row19941Orientation.signs 32 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3b7a380a3975321539543b043a0436052a67143519541a341534150415431a0314031612043baa3b4a1b460b49184653254b1b67184b064b02130632061203210)) = box19941_29_gram300_run0 := by decide +kernel

private def box19941_29_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram300_run0.bind (run row19941Orientation.signs 32 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3))).map Grid.toRows)
private def box19941_29_gram300_run32 : Option (Grid 12) := box19941_29_gram300_run32Rows.map Grid.ofRows
private theorem box19941_29_gram300_run32_eq : (box19941_29_gram300_run0.bind (run row19941Orientation.signs 32 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3)) = box19941_29_gram300_run32 := by decide +kernel

private def box19941_29_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram300_run32.bind (run row19941Orientation.signs 19 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b4))).map Grid.toRows)
private def box19941_29_gram300_run64 : Option (Grid 12) := box19941_29_gram300_run64Rows.map Grid.ofRows
private theorem box19941_29_gram300_run64_eq : (box19941_29_gram300_run32.bind (run row19941Orientation.signs 19 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b4)) = box19941_29_gram300_run64 := by decide +kernel

private theorem box19941_29_gram300_run : box19941_29_gram299_left.bind (run row19941Orientation.signs 83 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3b7a380a3975321539543b043a0436052a67143519541a341534150415431a0314031612043baa3b4a1b460b49184653254b1b67184b064b02130632061203210) = box19941_29_gram300_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3b7a380a3975321539543b043a0436052a67143519541a341534150415431a0314031612043baa3b4a1b460b49184653254b1b67184b064b02130632061203210 box19941_29_gram300_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3 box19941_29_gram300_run32_eq (box19941_29_gram300_run64_eq))

def box19941_29_gram300 : Tree 12 := .close 83 0x90649062605265325031403164b063b092a0a940b640b6306320321043bab6a79076a9b4a0b460b49084b7a3b0a380a3a253215360526532a5b1b671a34153419041a0315031403184b064b0a630a13021306320321043bab6a7a5b4a0b49184a8b384b3a0b3b7a380a3975321539543b043a0436052a67143519541a341534150415431a0314031612043baa3b4a1b460b49184653254b1b67184b064b02130632061203210
private theorem box19941_29_gram300_checked : box19941_29_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram299_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram300_run (by decide +kernel)

private def box19941_29_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram299_right.bind (run row19941Orientation.signs 7 0x43515341403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_29_gram301_run0 : Option (Grid 12) := box19941_29_gram301_run0Rows.map Grid.ofRows
private theorem box19941_29_gram301_run0_eq : (box19941_29_gram299_right.bind (run row19941Orientation.signs 7 0x43515341403143baa5b4a1b454b1)) = box19941_29_gram301_run0 := by decide +kernel

private theorem box19941_29_gram301_run : box19941_29_gram299_right.bind (run row19941Orientation.signs 7 0x43515341403143baa5b4a1b454b1) = box19941_29_gram301_run0 :=
  box19941_29_gram301_run0_eq

private def box19941_29_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram301_run0 0 0 4 11 (46202340014964) false).map Grid.toRows)
private def box19941_29_gram301_left : Option (Grid 12) := box19941_29_gram301_leftRows.map Grid.ofRows
private theorem box19941_29_gram301_left_eq : splitChild? row19941Orientation.signs box19941_29_gram301_run0 0 0 4 11 (46202340014964) false = box19941_29_gram301_left := by decide +kernel

private def box19941_29_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram301_run0 0 0 4 11 (46202340014964) true).map Grid.toRows)
private def box19941_29_gram301_right : Option (Grid 12) := box19941_29_gram301_rightRows.map Grid.ofRows
private theorem box19941_29_gram301_right_eq : splitChild? row19941Orientation.signs box19941_29_gram301_run0 0 0 4 11 (46202340014964) true = box19941_29_gram301_right := by decide +kernel

private def box19941_29_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram301_left.bind (run row19941Orientation.signs 32 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a630213063206120321043bab6a79184a8b3b7a3b0a380a321536052a6324351a051a34153415041403184b0a6306320321043baa9b4a5b4a3b4a1b4a0b4a253215354b1a051))).map Grid.toRows)
private def box19941_29_gram302_run0 : Option (Grid 12) := box19941_29_gram302_run0Rows.map Grid.ofRows
private theorem box19941_29_gram302_run0_eq : (box19941_29_gram301_left.bind (run row19941Orientation.signs 32 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a630213063206120321043bab6a79184a8b3b7a3b0a380a321536052a6324351a051a34153415041403184b0a6306320321043baa9b4a5b4a3b4a1b4a0b4a253215354b1a051)) = box19941_29_gram302_run0 := by decide +kernel

private def box19941_29_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram302_run0.bind (run row19941Orientation.signs 32 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a63021306320))).map Grid.toRows)
private def box19941_29_gram302_run32 : Option (Grid 12) := box19941_29_gram302_run32Rows.map Grid.ofRows
private theorem box19941_29_gram302_run32_eq : (box19941_29_gram302_run0.bind (run row19941Orientation.signs 32 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a63021306320)) = box19941_29_gram302_run32 := by decide +kernel

private def box19941_29_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram302_run32.bind (run row19941Orientation.signs 21 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b0))).map Grid.toRows)
private def box19941_29_gram302_run64 : Option (Grid 12) := box19941_29_gram302_run64Rows.map Grid.ofRows
private theorem box19941_29_gram302_run64_eq : (box19941_29_gram302_run32.bind (run row19941Orientation.signs 21 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b0)) = box19941_29_gram302_run64 := by decide +kernel

private theorem box19941_29_gram302_run : box19941_29_gram301_left.bind (run row19941Orientation.signs 85 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a630213063206120321043bab6a79184a8b3b7a3b0a380a321536052a6324351a051a34153415041403184b0a6306320321043baa9b4a5b4a3b4a1b4a0b4a253215354b1a051) = box19941_29_gram302_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a630213063206120321043bab6a79184a8b3b7a3b0a380a321536052a6324351a051a34153415041403184b0a6306320321043baa9b4a5b4a3b4a1b4a0b4a253215354b1a051 box19941_29_gram302_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a63021306320 box19941_29_gram302_run32_eq (box19941_29_gram302_run64_eq))

def box19941_29_gram302 : Tree 12 := .close 85 0x908490626052653263b092a0b6908490b98060b49084b65480a3a25390626052653292315031403184b064b0b68021306320321043bab6a7a0b460b4869493849184a8b3b7a381a3b0a380a3215360526532b671a051a341534190415031403184b064b0a630213063206120321043bab6a79184a8b3b7a3b0a380a321536052a6324351a051a34153415041403184b0a6306320321043baa9b4a5b4a3b4a1b4a0b4a253215354b1a051
private theorem box19941_29_gram302_checked : box19941_29_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram301_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram302_run (by decide +kernel)

private def box19941_29_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram301_right.bind (run row19941Orientation.signs 32 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320321043baa0b460b49184a8b3b7a3b0a380a321536052b671a051a3415031403184b021306120321043baa8b380a321534351a051a341534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_29_gram303_run0 : Option (Grid 12) := box19941_29_gram303_run0Rows.map Grid.ofRows
private theorem box19941_29_gram303_run0_eq : (box19941_29_gram301_right.bind (run row19941Orientation.signs 32 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320321043baa0b460b49184a8b3b7a3b0a380a321536052b671a051a3415031403184b021306120321043baa8b380a321534351a051a341534143baa5b4a1b454b1)) = box19941_29_gram303_run0 := by decide +kernel

private def box19941_29_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram303_run0.bind (run row19941Orientation.signs 18 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320))).map Grid.toRows)
private def box19941_29_gram303_run32 : Option (Grid 12) := box19941_29_gram303_run32Rows.map Grid.ofRows
private theorem box19941_29_gram303_run32_eq : (box19941_29_gram303_run0.bind (run row19941Orientation.signs 18 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320)) = box19941_29_gram303_run32 := by decide +kernel

private theorem box19941_29_gram303_run : box19941_29_gram301_right.bind (run row19941Orientation.signs 50 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320321043baa0b460b49184a8b3b7a3b0a380a321536052b671a051a3415031403184b021306120321043baa8b380a321534351a051a341534143baa5b4a1b454b1) = box19941_29_gram303_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320321043baa0b460b49184a8b3b7a3b0a380a321536052b671a051a3415031403184b021306120321043baa8b380a321534351a051a341534143baa5b4a1b454b1 box19941_29_gram303_run0_eq (box19941_29_gram303_run32_eq)

private def box19941_29_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram303_run32 0 0 1 11 (79952770717214) false).map Grid.toRows)
private def box19941_29_gram303_left : Option (Grid 12) := box19941_29_gram303_leftRows.map Grid.ofRows
private theorem box19941_29_gram303_left_eq : splitChild? row19941Orientation.signs box19941_29_gram303_run32 0 0 1 11 (79952770717214) false = box19941_29_gram303_left := by decide +kernel

private def box19941_29_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram303_run32 0 0 1 11 (79952770717214) true).map Grid.toRows)
private def box19941_29_gram303_right : Option (Grid 12) := box19941_29_gram303_rightRows.map Grid.ofRows
private theorem box19941_29_gram303_right_eq : splitChild? row19941Orientation.signs box19941_29_gram303_run32 0 0 1 11 (79952770717214) true = box19941_29_gram303_right := by decide +kernel

private def box19941_29_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram303_left.bind (run row19941Orientation.signs 32 0x60b4b064b654b054b6a3506260526532a34164b063b0b6a0b680a63063203210a1b4a0b460b4869480a321536052653264b154b143b1a0b150b140b1b051b031b6802130632061203210))).map Grid.toRows)
private def box19941_29_gram304_run0 : Option (Grid 12) := box19941_29_gram304_run0Rows.map Grid.ofRows
private theorem box19941_29_gram304_run0_eq : (box19941_29_gram303_left.bind (run row19941Orientation.signs 32 0x60b4b064b654b054b6a3506260526532a34164b063b0b6a0b680a63063203210a1b4a0b460b4869480a321536052653264b154b143b1a0b150b140b1b051b031b6802130632061203210)) = box19941_29_gram304_run0 := by decide +kernel

private def box19941_29_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram304_run0.bind (run row19941Orientation.signs 5 0x60b4b064b654b054b6a3))).map Grid.toRows)
private def box19941_29_gram304_run32 : Option (Grid 12) := box19941_29_gram304_run32Rows.map Grid.ofRows
private theorem box19941_29_gram304_run32_eq : (box19941_29_gram304_run0.bind (run row19941Orientation.signs 5 0x60b4b064b654b054b6a3)) = box19941_29_gram304_run32 := by decide +kernel

private theorem box19941_29_gram304_run : box19941_29_gram303_left.bind (run row19941Orientation.signs 37 0x60b4b064b654b054b6a3506260526532a34164b063b0b6a0b680a63063203210a1b4a0b460b4869480a321536052653264b154b143b1a0b150b140b1b051b031b6802130632061203210) = box19941_29_gram304_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x60b4b064b654b054b6a3506260526532a34164b063b0b6a0b680a63063203210a1b4a0b460b4869480a321536052653264b154b143b1a0b150b140b1b051b031b6802130632061203210 box19941_29_gram304_run0_eq (box19941_29_gram304_run32_eq)

def box19941_29_gram304 : Tree 12 := .close 37 0x60b4b064b654b054b6a3506260526532a34164b063b0b6a0b680a63063203210a1b4a0b460b4869480a321536052653264b154b143b1a0b150b140b1b051b031b6802130632061203210
private theorem box19941_29_gram304_checked : box19941_29_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram304_run (by decide +kernel)

private def box19941_29_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram303_right.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231403184b064b0b68060b4869493849184b654a8b3b0a380a3605265324351a051a34184b064b0b68063203210b6a7a1b481b360526532a5b154b150b1b051b731))).map Grid.toRows)
private def box19941_29_gram305_run0 : Option (Grid 12) := box19941_29_gram305_run0Rows.map Grid.ofRows
private theorem box19941_29_gram305_run0_eq : (box19941_29_gram303_right.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231403184b064b0b68060b4869493849184b654a8b3b0a380a3605265324351a051a34184b064b0b68063203210b6a7a1b481b360526532a5b154b150b1b051b731)) = box19941_29_gram305_run0 := by decide +kernel

private def box19941_29_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram305_run0.bind (run row19941Orientation.signs 25 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231))).map Grid.toRows)
private def box19941_29_gram305_run32 : Option (Grid 12) := box19941_29_gram305_run32Rows.map Grid.ofRows
private theorem box19941_29_gram305_run32_eq : (box19941_29_gram305_run0.bind (run row19941Orientation.signs 25 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231)) = box19941_29_gram305_run32 := by decide +kernel

private theorem box19941_29_gram305_run : box19941_29_gram303_right.bind (run row19941Orientation.signs 57 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231403184b064b0b68060b4869493849184b654a8b3b0a380a3605265324351a051a34184b064b0b68063203210b6a7a1b481b360526532a5b154b150b1b051b731) = box19941_29_gram305_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231403184b064b0b68060b4869493849184b654a8b3b0a380a3605265324351a051a34184b064b0b68063203210b6a7a1b481b360526532a5b154b150b1b051b731 box19941_29_gram305_run0_eq (box19941_29_gram305_run32_eq)

def box19941_29_gram305 : Tree 12 := .close 57 0x908480a3a063a65390626052653250b140b1a8b084b063b092a0a940a0b460b49084b054b0a380a3a25390625062a3419231403184b064b0b68060b4869493849184b654a8b3b0a380a3605265324351a051a34184b064b0b68063203210b6a7a1b481b360526532a5b154b150b1b051b731
private theorem box19941_29_gram305_checked : box19941_29_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram305_run (by decide +kernel)

def box19941_29_gram303 : Tree 12 := .split 50 0x61b460b4869464b0b6808694215364b0b680869464b0b6a79041403184b0a63021306320321043baa0b460b49184a8b3b7a3b0a380a321536052b671a051a3415031403184b021306120321043baa8b380a321534351a051a341534143baa5b4a1b454b1 1 11 (79952770717214) box19941_29_gram304 box19941_29_gram305
private theorem box19941_29_gram303_checked : box19941_29_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram301_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram303_run box19941_29_gram303_left_eq box19941_29_gram303_right_eq box19941_29_gram304_checked box19941_29_gram305_checked

def box19941_29_gram301 : Tree 12 := .split 7 0x43515341403143baa5b4a1b454b1 4 11 (46202340014964) box19941_29_gram302 box19941_29_gram303
private theorem box19941_29_gram301_checked : box19941_29_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram299_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram301_run box19941_29_gram301_left_eq box19941_29_gram301_right_eq box19941_29_gram302_checked box19941_29_gram303_checked

def box19941_29_gram299 : Tree 12 := .split 29 0x2153b652605265322130652063206052603250b1657161203210b073615321536052708153415041403143ba93b8a8b387b3a1b381b3b671b731 4 11 (40577268231256) box19941_29_gram300 box19941_29_gram301
private theorem box19941_29_gram299_checked : box19941_29_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram298_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram299_run box19941_29_gram299_left_eq box19941_29_gram299_right_eq box19941_29_gram300_checked box19941_29_gram301_checked

private def box19941_29_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram298_right.bind (run row19941Orientation.signs 6 0x51b3b15353b1534154b343b1))).map Grid.toRows)
private def box19941_29_gram306_run0 : Option (Grid 12) := box19941_29_gram306_run0Rows.map Grid.ofRows
private theorem box19941_29_gram306_run0_eq : (box19941_29_gram298_right.bind (run row19941Orientation.signs 6 0x51b3b15353b1534154b343b1)) = box19941_29_gram306_run0 := by decide +kernel

private theorem box19941_29_gram306_run : box19941_29_gram298_right.bind (run row19941Orientation.signs 6 0x51b3b15353b1534154b343b1) = box19941_29_gram306_run0 :=
  box19941_29_gram306_run0_eq

def box19941_29_gram306 : Tree 12 := .close 6 0x51b3b15353b1534154b343b1
private theorem box19941_29_gram306_checked : box19941_29_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram298_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram306_run (by decide +kernel)

def box19941_29_gram298 : Tree 12 := .split 7 0xa341a2b5a5b4a1b454b1b251b051 3 11 (-108078129635757) box19941_29_gram299 box19941_29_gram306
private theorem box19941_29_gram298_checked : box19941_29_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram297_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram298_run box19941_29_gram298_left_eq box19941_29_gram298_right_eq box19941_29_gram299_checked box19941_29_gram306_checked

private def box19941_29_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram297_right.bind (run row19941Orientation.signs 29 0x6032321070b474a32153a04360526532a34150414031213063203210215360526571435153416120a5b4a1b4a0b4605254b150b1b051b041b731))).map Grid.toRows)
private def box19941_29_gram307_run0 : Option (Grid 12) := box19941_29_gram307_run0Rows.map Grid.ofRows
private theorem box19941_29_gram307_run0_eq : (box19941_29_gram297_right.bind (run row19941Orientation.signs 29 0x6032321070b474a32153a04360526532a34150414031213063203210215360526571435153416120a5b4a1b4a0b4605254b150b1b051b041b731)) = box19941_29_gram307_run0 := by decide +kernel

private theorem box19941_29_gram307_run : box19941_29_gram297_right.bind (run row19941Orientation.signs 29 0x6032321070b474a32153a04360526532a34150414031213063203210215360526571435153416120a5b4a1b4a0b4605254b150b1b051b041b731) = box19941_29_gram307_run0 :=
  box19941_29_gram307_run0_eq

private def box19941_29_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram307_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram307_left : Option (Grid 12) := box19941_29_gram307_leftRows.map Grid.ofRows
private theorem box19941_29_gram307_left_eq : splitChild? row19941Orientation.signs box19941_29_gram307_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram307_left := by decide +kernel

private def box19941_29_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram307_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram307_right : Option (Grid 12) := box19941_29_gram307_rightRows.map Grid.ofRows
private theorem box19941_29_gram307_right_eq : splitChild? row19941Orientation.signs box19941_29_gram307_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram307_right := by decide +kernel

private def box19941_29_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram307_left.bind (run row19941Orientation.signs 32 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0a6302130632060b4918481a3b0a380a3605250b1b6715341a031403184b043bab6a7a8b387b3a1b3b7a3b0a380a3a341a031a630a8b3a1b381b3a0b343b16320))).map Grid.toRows)
private def box19941_29_gram308_run0 : Option (Grid 12) := box19941_29_gram308_run0Rows.map Grid.ofRows
private theorem box19941_29_gram308_run0_eq : (box19941_29_gram307_left.bind (run row19941Orientation.signs 32 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0a6302130632060b4918481a3b0a380a3605250b1b6715341a031403184b043bab6a7a8b387b3a1b3b7a3b0a380a3a341a031a630a8b3a1b381b3a0b343b16320)) = box19941_29_gram308_run0 := by decide +kernel

private def box19941_29_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram308_run0.bind (run row19941Orientation.signs 22 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0))).map Grid.toRows)
private def box19941_29_gram308_run32 : Option (Grid 12) := box19941_29_gram308_run32Rows.map Grid.ofRows
private theorem box19941_29_gram308_run32_eq : (box19941_29_gram308_run0.bind (run row19941Orientation.signs 22 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0)) = box19941_29_gram308_run32 := by decide +kernel

private theorem box19941_29_gram308_run : box19941_29_gram307_left.bind (run row19941Orientation.signs 54 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0a6302130632060b4918481a3b0a380a3605250b1b6715341a031403184b043bab6a7a8b387b3a1b3b7a3b0a380a3a341a031a630a8b3a1b381b3a0b343b16320) = box19941_29_gram308_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0a6302130632060b4918481a3b0a380a3605250b1b6715341a031403184b043bab6a7a8b387b3a1b3b7a3b0a380a3a341a031a630a8b3a1b381b3a0b343b16320 box19941_29_gram308_run0_eq (box19941_29_gram308_run32_eq)

def box19941_29_gram308 : Tree 12 := .close 54 0x8094906292312130321093b891b460b464b0b980b940b6a79076908470b321536052653250b19781904184b0a6302130632060b4918481a3b0a380a3605250b1b6715341a031403184b043bab6a7a8b387b3a1b3b7a3b0a380a3a341a031a630a8b3a1b381b3a0b343b16320
private theorem box19941_29_gram308_checked : box19941_29_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram307_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram308_run (by decide +kernel)

private def box19941_29_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram307_right.bind (run row19941Orientation.signs 32 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0a630213063203210b6a7a1b5a0b4a5b3b0a3215360526532b671534150415431a0314031a630213063206120321043baa1b5a0b4a5b3a0b3b7a3b0a321532130))).map Grid.toRows)
private def box19941_29_gram309_run0 : Option (Grid 12) := box19941_29_gram309_run0Rows.map Grid.ofRows
private theorem box19941_29_gram309_run0_eq : (box19941_29_gram307_right.bind (run row19941Orientation.signs 32 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0a630213063203210b6a7a1b5a0b4a5b3b0a3215360526532b671534150415431a0314031a630213063206120321043baa1b5a0b4a5b3a0b3b7a3b0a321532130)) = box19941_29_gram309_run0 := by decide +kernel

private def box19941_29_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram309_run0.bind (run row19941Orientation.signs 30 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0))).map Grid.toRows)
private def box19941_29_gram309_run32 : Option (Grid 12) := box19941_29_gram309_run32Rows.map Grid.ofRows
private theorem box19941_29_gram309_run32_eq : (box19941_29_gram309_run0.bind (run row19941Orientation.signs 30 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0)) = box19941_29_gram309_run32 := by decide +kernel

private theorem box19941_29_gram309_run : box19941_29_gram307_right.bind (run row19941Orientation.signs 62 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0a630213063203210b6a7a1b5a0b4a5b3b0a3215360526532b671534150415431a0314031a630213063206120321043baa1b5a0b4a5b3a0b3b7a3b0a321532130) = box19941_29_gram309_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0a630213063203210b6a7a1b5a0b4a5b3b0a3215360526532b671534150415431a0314031a630213063206120321043baa1b5a0b4a5b3a0b3b7a3b0a321532130 box19941_29_gram309_run0_eq (box19941_29_gram309_run32_eq)

def box19941_29_gram309 : Tree 12 := .close 62 0x312032a6a2b521b563a5b2a5a5b3a2b3b2a3a563a263a653b2535362653263b0b63063203210b6a721b560b4b0a3b2536052653250b1b251a03164b0a630213063203210b6a7a1b5a0b4a5b3b0a3215360526532b671534150415431a0314031a630213063206120321043baa1b5a0b4a5b3a0b3b7a3b0a321532130
private theorem box19941_29_gram309_checked : box19941_29_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram307_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram309_run (by decide +kernel)

def box19941_29_gram307 : Tree 12 := .split 29 0x6032321070b474a32153a04360526532a34150414031213063203210215360526571435153416120a5b4a1b4a0b4605254b150b1b051b041b731 3 11 (-108078129635757) box19941_29_gram308 box19941_29_gram309
private theorem box19941_29_gram307_checked : box19941_29_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram297_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram307_run box19941_29_gram307_left_eq box19941_29_gram307_right_eq box19941_29_gram308_checked box19941_29_gram309_checked

def box19941_29_gram297 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (85577842500922) box19941_29_gram298 box19941_29_gram307
theorem box19941_29_gram297_checked : box19941_29_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram297_run box19941_29_gram297_left_eq box19941_29_gram297_right_eq box19941_29_gram298_checked box19941_29_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
