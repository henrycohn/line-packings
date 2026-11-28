module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box00.Bounds

/-! # Gram checks for row 27516 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_0_gram1_run : box27516_0_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_0_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_0_gram0_left

private def box27516_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram0_left 0 0 1 9 (95571231008005) false).map Grid.toRows)
private def box27516_0_gram1_left : Option (Grid 12) := box27516_0_gram1_leftRows.map Grid.ofRows
private theorem box27516_0_gram1_left_eq : splitChild? row27516Orientation.signs box27516_0_gram0_left 0 0 1 9 (95571231008005) false = box27516_0_gram1_left := by decide +kernel

private def box27516_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram0_left 0 0 1 9 (95571231008005) true).map Grid.toRows)
private def box27516_0_gram1_right : Option (Grid 12) := box27516_0_gram1_rightRows.map Grid.ofRows
private theorem box27516_0_gram1_right_eq : splitChild? row27516Orientation.signs box27516_0_gram0_left 0 0 1 9 (95571231008005) true = box27516_0_gram1_right := by decide +kernel

private def box27516_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram1_left.bind (run row27516Orientation.signs 2 0x76919641))).map Grid.toRows)
private def box27516_0_gram2_run0 : Option (Grid 12) := box27516_0_gram2_run0Rows.map Grid.ofRows
private theorem box27516_0_gram2_run0_eq : (box27516_0_gram1_left.bind (run row27516Orientation.signs 2 0x76919641)) = box27516_0_gram2_run0 := by decide +kernel

private theorem box27516_0_gram2_run : box27516_0_gram1_left.bind (run row27516Orientation.signs 2 0x76919641) = box27516_0_gram2_run0 :=
  box27516_0_gram2_run0_eq

private def box27516_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram2_run0 0 0 5 9 (-146943358171391) false).map Grid.toRows)
private def box27516_0_gram2_left : Option (Grid 12) := box27516_0_gram2_leftRows.map Grid.ofRows
private theorem box27516_0_gram2_left_eq : splitChild? row27516Orientation.signs box27516_0_gram2_run0 0 0 5 9 (-146943358171391) false = box27516_0_gram2_left := by decide +kernel

private def box27516_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram2_run0 0 0 5 9 (-146943358171391) true).map Grid.toRows)
private def box27516_0_gram2_right : Option (Grid 12) := box27516_0_gram2_rightRows.map Grid.ofRows
private theorem box27516_0_gram2_right_eq : splitChild? row27516Orientation.signs box27516_0_gram2_run0 0 0 5 9 (-146943358171391) true = box27516_0_gram2_right := by decide +kernel

private def box27516_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram2_left.bind (run row27516Orientation.signs 32 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a873a8a3988593a9838741734171909510a39865b38193a9837062769150417190a3988594639460949184965484935493a98370624031a398439575946094a953))).map Grid.toRows)
private def box27516_0_gram3_run0 : Option (Grid 12) := box27516_0_gram3_run0Rows.map Grid.ofRows
private theorem box27516_0_gram3_run0_eq : (box27516_0_gram2_left.bind (run row27516Orientation.signs 32 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a873a8a3988593a9838741734171909510a39865b38193a9837062769150417190a3988594639460949184965484935493a98370624031a398439575946094a953)) = box27516_0_gram3_run0 := by decide +kernel

private def box27516_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram3_run0.bind (run row27516Orientation.signs 22 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a8))).map Grid.toRows)
private def box27516_0_gram3_run32 : Option (Grid 12) := box27516_0_gram3_run32Rows.map Grid.ofRows
private theorem box27516_0_gram3_run32_eq : (box27516_0_gram3_run0.bind (run row27516Orientation.signs 22 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a8)) = box27516_0_gram3_run32 := by decide +kernel

private theorem box27516_0_gram3_run : box27516_0_gram2_left.bind (run row27516Orientation.signs 54 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a873a8a3988593a9838741734171909510a39865b38193a9837062769150417190a3988594639460949184965484935493a98370624031a398439575946094a953) = box27516_0_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a873a8a3988593a9838741734171909510a39865b38193a9837062769150417190a3988594639460949184965484935493a98370624031a398439575946094a953 box27516_0_gram3_run0_eq (box27516_0_gram3_run32_eq)

def box27516_0_gram3 : Tree 12 := .close 54 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653a398735475a3a98375a873a8a3988593a9838741734171909510a39865b38193a9837062769150417190a3988594639460949184965484935493a98370624031a398439575946094a953
private theorem box27516_0_gram3_checked : box27516_0_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram3_run (by decide +kernel)

private def box27516_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram2_right.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_0_gram4_run0 : Option (Grid 12) := box27516_0_gram4_run0Rows.map Grid.ofRows
private theorem box27516_0_gram4_run0_eq : (box27516_0_gram2_right.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_0_gram4_run0 := by decide +kernel

private theorem box27516_0_gram4_run : box27516_0_gram2_right.bind (run row27516Orientation.signs 1 0x65b9) = box27516_0_gram4_run0 :=
  box27516_0_gram4_run0_eq

private def box27516_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram4_run0 0 0 1 9 (70005857480957) false).map Grid.toRows)
private def box27516_0_gram4_left : Option (Grid 12) := box27516_0_gram4_leftRows.map Grid.ofRows
private theorem box27516_0_gram4_left_eq : splitChild? row27516Orientation.signs box27516_0_gram4_run0 0 0 1 9 (70005857480957) false = box27516_0_gram4_left := by decide +kernel

private def box27516_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram4_run0 0 0 1 9 (70005857480957) true).map Grid.toRows)
private def box27516_0_gram4_right : Option (Grid 12) := box27516_0_gram4_rightRows.map Grid.ofRows
private theorem box27516_0_gram4_right_eq : splitChild? row27516Orientation.signs box27516_0_gram4_run0 0 0 1 9 (70005857480957) true = box27516_0_gram4_right := by decide +kernel

private def box27516_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram4_left.bind (run row27516Orientation.signs 32 0x85a787a575638561536187417341862171902190927082709740874092307620612032106394609465b38193706286917691439196412160612063948194719460949184849343918091409196419041))).map Grid.toRows)
private def box27516_0_gram5_run0 : Option (Grid 12) := box27516_0_gram5_run0Rows.map Grid.ofRows
private theorem box27516_0_gram5_run0_eq : (box27516_0_gram4_left.bind (run row27516Orientation.signs 32 0x85a787a575638561536187417341862171902190927082709740874092307620612032106394609465b38193706286917691439196412160612063948194719460949184849343918091409196419041)) = box27516_0_gram5_run0 := by decide +kernel

private def box27516_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram5_run0.bind (run row27516Orientation.signs 8 0x85a787a5756385615361874173418621))).map Grid.toRows)
private def box27516_0_gram5_run32 : Option (Grid 12) := box27516_0_gram5_run32Rows.map Grid.ofRows
private theorem box27516_0_gram5_run32_eq : (box27516_0_gram5_run0.bind (run row27516Orientation.signs 8 0x85a787a5756385615361874173418621)) = box27516_0_gram5_run32 := by decide +kernel

private theorem box27516_0_gram5_run : box27516_0_gram4_left.bind (run row27516Orientation.signs 40 0x85a787a575638561536187417341862171902190927082709740874092307620612032106394609465b38193706286917691439196412160612063948194719460949184849343918091409196419041) = box27516_0_gram5_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0x85a787a575638561536187417341862171902190927082709740874092307620612032106394609465b38193706286917691439196412160612063948194719460949184849343918091409196419041 box27516_0_gram5_run0_eq (box27516_0_gram5_run32_eq)

def box27516_0_gram5 : Tree 12 := .close 40 0x85a787a575638561536187417341862171902190927082709740874092307620612032106394609465b38193706286917691439196412160612063948194719460949184849343918091409196419041
private theorem box27516_0_gram5_checked : box27516_0_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram5_run (by decide +kernel)

private def box27516_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram4_right.bind (run row27516Orientation.signs 13 0x70627691719070622160403160948193a0834391809196419031))).map Grid.toRows)
private def box27516_0_gram6_run0 : Option (Grid 12) := box27516_0_gram6_run0Rows.map Grid.ofRows
private theorem box27516_0_gram6_run0_eq : (box27516_0_gram4_right.bind (run row27516Orientation.signs 13 0x70627691719070622160403160948193a0834391809196419031)) = box27516_0_gram6_run0 := by decide +kernel

private theorem box27516_0_gram6_run : box27516_0_gram4_right.bind (run row27516Orientation.signs 13 0x70627691719070622160403160948193a0834391809196419031) = box27516_0_gram6_run0 :=
  box27516_0_gram6_run0_eq

private def box27516_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram6_run0 0 0 5 9 (-124920115683307) false).map Grid.toRows)
private def box27516_0_gram6_left : Option (Grid 12) := box27516_0_gram6_leftRows.map Grid.ofRows
private theorem box27516_0_gram6_left_eq : splitChild? row27516Orientation.signs box27516_0_gram6_run0 0 0 5 9 (-124920115683307) false = box27516_0_gram6_left := by decide +kernel

private def box27516_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram6_run0 0 0 5 9 (-124920115683307) true).map Grid.toRows)
private def box27516_0_gram6_right : Option (Grid 12) := box27516_0_gram6_rightRows.map Grid.ofRows
private theorem box27516_0_gram6_right_eq : splitChild? row27516Orientation.signs box27516_0_gram6_run0 0 0 5 9 (-124920115683307) true = box27516_0_gram6_right := by decide +kernel

private def box27516_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram6_left.bind (run row27516Orientation.signs 7 0xa398a983a398a970a05454915091))).map Grid.toRows)
private def box27516_0_gram7_run0 : Option (Grid 12) := box27516_0_gram7_run0Rows.map Grid.ofRows
private theorem box27516_0_gram7_run0_eq : (box27516_0_gram6_left.bind (run row27516Orientation.signs 7 0xa398a983a398a970a05454915091)) = box27516_0_gram7_run0 := by decide +kernel

private theorem box27516_0_gram7_run : box27516_0_gram6_left.bind (run row27516Orientation.signs 7 0xa398a983a398a970a05454915091) = box27516_0_gram7_run0 :=
  box27516_0_gram7_run0_eq

private def box27516_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram7_run0 0 0 1 9 (82788544244481) false).map Grid.toRows)
private def box27516_0_gram7_left : Option (Grid 12) := box27516_0_gram7_leftRows.map Grid.ofRows
private theorem box27516_0_gram7_left_eq : splitChild? row27516Orientation.signs box27516_0_gram7_run0 0 0 1 9 (82788544244481) false = box27516_0_gram7_left := by decide +kernel

private def box27516_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram7_run0 0 0 1 9 (82788544244481) true).map Grid.toRows)
private def box27516_0_gram7_right : Option (Grid 12) := box27516_0_gram7_rightRows.map Grid.ofRows
private theorem box27516_0_gram7_right_eq : splitChild? row27516Orientation.signs box27516_0_gram7_run0 0 0 1 9 (82788544244481) true = box27516_0_gram7_right := by decide +kernel

private def box27516_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram7_left.bind (run row27516Orientation.signs 30 0x73a8a3b7ba95b7a3a983ba73b763874173417190a970b7a873a8a398ba95b8956394b7648193a983b453706276918591549143918741964190317190))).map Grid.toRows)
private def box27516_0_gram8_run0 : Option (Grid 12) := box27516_0_gram8_run0Rows.map Grid.ofRows
private theorem box27516_0_gram8_run0_eq : (box27516_0_gram7_left.bind (run row27516Orientation.signs 30 0x73a8a3b7ba95b7a3a983ba73b763874173417190a970b7a873a8a398ba95b8956394b7648193a983b453706276918591549143918741964190317190)) = box27516_0_gram8_run0 := by decide +kernel

private theorem box27516_0_gram8_run : box27516_0_gram7_left.bind (run row27516Orientation.signs 30 0x73a8a3b7ba95b7a3a983ba73b763874173417190a970b7a873a8a398ba95b8956394b7648193a983b453706276918591549143918741964190317190) = box27516_0_gram8_run0 :=
  box27516_0_gram8_run0_eq

def box27516_0_gram8 : Tree 12 := .close 30 0x73a8a3b7ba95b7a3a983ba73b763874173417190a970b7a873a8a398ba95b8956394b7648193a983b453706276918591549143918741964190317190
private theorem box27516_0_gram8_checked : box27516_0_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram8_run (by decide +kernel)

private def box27516_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram7_right.bind (run row27516Orientation.signs 32 0xa398a3b7a9b5ba95a9857354ba73b76276918591b26173417190a9702160b210b7a875a8a398ba95b895b195b09460948193b093a983b4537062769185915491539143914091874190317190))).map Grid.toRows)
private def box27516_0_gram9_run0 : Option (Grid 12) := box27516_0_gram9_run0Rows.map Grid.ofRows
private theorem box27516_0_gram9_run0_eq : (box27516_0_gram7_right.bind (run row27516Orientation.signs 32 0xa398a3b7a9b5ba95a9857354ba73b76276918591b26173417190a9702160b210b7a875a8a398ba95b895b195b09460948193b093a983b4537062769185915491539143914091874190317190)) = box27516_0_gram9_run0 := by decide +kernel

private def box27516_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram9_run0.bind (run row27516Orientation.signs 6 0xa398a3b7a9b5ba95a9857354))).map Grid.toRows)
private def box27516_0_gram9_run32 : Option (Grid 12) := box27516_0_gram9_run32Rows.map Grid.ofRows
private theorem box27516_0_gram9_run32_eq : (box27516_0_gram9_run0.bind (run row27516Orientation.signs 6 0xa398a3b7a9b5ba95a9857354)) = box27516_0_gram9_run32 := by decide +kernel

private theorem box27516_0_gram9_run : box27516_0_gram7_right.bind (run row27516Orientation.signs 38 0xa398a3b7a9b5ba95a9857354ba73b76276918591b26173417190a9702160b210b7a875a8a398ba95b895b195b09460948193b093a983b4537062769185915491539143914091874190317190) = box27516_0_gram9_run32 :=
  run_from_eq row27516Orientation.signs 32 6 0xa398a3b7a9b5ba95a9857354ba73b76276918591b26173417190a9702160b210b7a875a8a398ba95b895b195b09460948193b093a983b4537062769185915491539143914091874190317190 box27516_0_gram9_run0_eq (box27516_0_gram9_run32_eq)

def box27516_0_gram9 : Tree 12 := .close 38 0xa398a3b7a9b5ba95a9857354ba73b76276918591b26173417190a9702160b210b7a875a8a398ba95b895b195b09460948193b093a983b4537062769185915491539143914091874190317190
private theorem box27516_0_gram9_checked : box27516_0_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram9_run (by decide +kernel)

def box27516_0_gram7 : Tree 12 := .split 7 0xa398a983a398a970a05454915091 1 9 (82788544244481) box27516_0_gram8 box27516_0_gram9
private theorem box27516_0_gram7_checked : box27516_0_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram7_run box27516_0_gram7_left_eq box27516_0_gram7_right_eq box27516_0_gram8_checked box27516_0_gram9_checked

private def box27516_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram6_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_0_gram10_run0 : Option (Grid 12) := box27516_0_gram10_run0Rows.map Grid.ofRows
private theorem box27516_0_gram10_run0_eq : (box27516_0_gram6_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_0_gram10_run0 := by decide +kernel

private theorem box27516_0_gram10_run : box27516_0_gram6_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_0_gram10_run0 :=
  box27516_0_gram10_run0_eq

private def box27516_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram10_run0 0 0 1 9 (82788544244481) false).map Grid.toRows)
private def box27516_0_gram10_left : Option (Grid 12) := box27516_0_gram10_leftRows.map Grid.ofRows
private theorem box27516_0_gram10_left_eq : splitChild? row27516Orientation.signs box27516_0_gram10_run0 0 0 1 9 (82788544244481) false = box27516_0_gram10_left := by decide +kernel

private def box27516_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram10_run0 0 0 1 9 (82788544244481) true).map Grid.toRows)
private def box27516_0_gram10_right : Option (Grid 12) := box27516_0_gram10_rightRows.map Grid.ofRows
private theorem box27516_0_gram10_right_eq : splitChild? row27516Orientation.signs box27516_0_gram10_run0 0 0 1 9 (82788544244481) true = box27516_0_gram10_right := by decide +kernel

private def box27516_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram10_left.bind (run row27516Orientation.signs 32 0x85a787a575b3b763b753765385618741734163418621759071902190927082709740923086206120321075a873a86394609465b3b763706286917691809187419641734140316021719082702160612086106394609481937062769184914391874196419031))).map Grid.toRows)
private def box27516_0_gram11_run0 : Option (Grid 12) := box27516_0_gram11_run0Rows.map Grid.ofRows
private theorem box27516_0_gram11_run0_eq : (box27516_0_gram10_left.bind (run row27516Orientation.signs 32 0x85a787a575b3b763b753765385618741734163418621759071902190927082709740923086206120321075a873a86394609465b3b763706286917691809187419641734140316021719082702160612086106394609481937062769184914391874196419031)) = box27516_0_gram11_run0 := by decide +kernel

private def box27516_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram11_run0.bind (run row27516Orientation.signs 19 0x85a787a575b3b763b75376538561874173416341862175907190219092708270974092308620))).map Grid.toRows)
private def box27516_0_gram11_run32 : Option (Grid 12) := box27516_0_gram11_run32Rows.map Grid.ofRows
private theorem box27516_0_gram11_run32_eq : (box27516_0_gram11_run0.bind (run row27516Orientation.signs 19 0x85a787a575b3b763b75376538561874173416341862175907190219092708270974092308620)) = box27516_0_gram11_run32 := by decide +kernel

private theorem box27516_0_gram11_run : box27516_0_gram10_left.bind (run row27516Orientation.signs 51 0x85a787a575b3b763b753765385618741734163418621759071902190927082709740923086206120321075a873a86394609465b3b763706286917691809187419641734140316021719082702160612086106394609481937062769184914391874196419031) = box27516_0_gram11_run32 :=
  run_from_eq row27516Orientation.signs 32 19 0x85a787a575b3b763b753765385618741734163418621759071902190927082709740923086206120321075a873a86394609465b3b763706286917691809187419641734140316021719082702160612086106394609481937062769184914391874196419031 box27516_0_gram11_run0_eq (box27516_0_gram11_run32_eq)

def box27516_0_gram11 : Tree 12 := .close 51 0x85a787a575b3b763b753765385618741734163418621759071902190927082709740923086206120321075a873a86394609465b3b763706286917691809187419641734140316021719082702160612086106394609481937062769184914391874196419031
private theorem box27516_0_gram11_checked : box27516_0_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram11_run (by decide +kernel)

private def box27516_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram10_right.bind (run row27516Orientation.signs 32 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a36372706276915261874196417590719021909270974092306120321075a873a8a398609465b37062769184918741734140317190a97021609740521063946094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_0_gram12_run0 : Option (Grid 12) := box27516_0_gram12_run0Rows.map Grid.ofRows
private theorem box27516_0_gram12_run0_eq : (box27516_0_gram10_right.bind (run row27516Orientation.signs 32 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a36372706276915261874196417590719021909270974092306120321075a873a8a398609465b37062769184918741734140317190a97021609740521063946094a05484938193a0837062769154914391809150914091964190317190)) = box27516_0_gram12_run0 := by decide +kernel

private def box27516_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram12_run0.bind (run row27516Orientation.signs 32 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a363727062769152618741964175907190219092709740923061203210))).map Grid.toRows)
private def box27516_0_gram12_run32 : Option (Grid 12) := box27516_0_gram12_run32Rows.map Grid.ofRows
private theorem box27516_0_gram12_run32_eq : (box27516_0_gram12_run0.bind (run row27516Orientation.signs 32 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a363727062769152618741964175907190219092709740923061203210)) = box27516_0_gram12_run32 := by decide +kernel

private def box27516_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram12_run32.bind (run row27516Orientation.signs 5 0x60727062765276326391))).map Grid.toRows)
private def box27516_0_gram12_run64 : Option (Grid 12) := box27516_0_gram12_run64Rows.map Grid.ofRows
private theorem box27516_0_gram12_run64_eq : (box27516_0_gram12_run32.bind (run row27516Orientation.signs 5 0x60727062765276326391)) = box27516_0_gram12_run64 := by decide +kernel

private theorem box27516_0_gram12_run : box27516_0_gram10_right.bind (run row27516Orientation.signs 69 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a36372706276915261874196417590719021909270974092306120321075a873a8a398609465b37062769184918741734140317190a97021609740521063946094a05484938193a0837062769154914391809150914091964190317190) = box27516_0_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 37 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a36372706276915261874196417590719021909270974092306120321075a873a8a398609465b37062769184918741734140317190a97021609740521063946094a05484938193a0837062769154914391809150914091964190317190 box27516_0_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 5 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a363727062769152618741964175907190219092709740923061203210 box27516_0_gram12_run32_eq (box27516_0_gram12_run64_eq))

def box27516_0_gram12 : Tree 12 := .close 69 0x6072706276527632639152613261603163212130762061205210321075a873a885a7509732656394609465b375a36372706276915261874196417590719021909270974092306120321075a873a8a398609465b37062769184918741734140317190a97021609740521063946094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_0_gram12_checked : box27516_0_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram12_run (by decide +kernel)

def box27516_0_gram10 : Tree 12 := .split 1 0x8593 1 9 (82788544244481) box27516_0_gram11 box27516_0_gram12
private theorem box27516_0_gram10_checked : box27516_0_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram10_run box27516_0_gram10_left_eq box27516_0_gram10_right_eq box27516_0_gram11_checked box27516_0_gram12_checked

def box27516_0_gram6 : Tree 12 := .split 13 0x70627691719070622160403160948193a0834391809196419031 5 9 (-124920115683307) box27516_0_gram7 box27516_0_gram10
private theorem box27516_0_gram6_checked : box27516_0_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram6_run box27516_0_gram6_left_eq box27516_0_gram6_right_eq box27516_0_gram7_checked box27516_0_gram10_checked

def box27516_0_gram4 : Tree 12 := .split 1 0x65b9 1 9 (70005857480957) box27516_0_gram5 box27516_0_gram6
private theorem box27516_0_gram4_checked : box27516_0_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram4_run box27516_0_gram4_left_eq box27516_0_gram4_right_eq box27516_0_gram5_checked box27516_0_gram6_checked

def box27516_0_gram2 : Tree 12 := .split 2 0x76919641 5 9 (-146943358171391) box27516_0_gram3 box27516_0_gram4
private theorem box27516_0_gram2_checked : box27516_0_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram2_run box27516_0_gram2_left_eq box27516_0_gram2_right_eq box27516_0_gram3_checked box27516_0_gram4_checked

private def box27516_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram1_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_0_gram13_run0 : Option (Grid 12) := box27516_0_gram13_run0Rows.map Grid.ofRows
private theorem box27516_0_gram13_run0_eq : (box27516_0_gram1_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_0_gram13_run0 := by decide +kernel

private theorem box27516_0_gram13_run : box27516_0_gram1_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_0_gram13_run0 :=
  box27516_0_gram13_run0_eq

private def box27516_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram13_run0 0 0 1 9 (121136604535053) false).map Grid.toRows)
private def box27516_0_gram13_left : Option (Grid 12) := box27516_0_gram13_leftRows.map Grid.ofRows
private theorem box27516_0_gram13_left_eq : splitChild? row27516Orientation.signs box27516_0_gram13_run0 0 0 1 9 (121136604535053) false = box27516_0_gram13_left := by decide +kernel

private def box27516_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram13_run0 0 0 1 9 (121136604535053) true).map Grid.toRows)
private def box27516_0_gram13_right : Option (Grid 12) := box27516_0_gram13_rightRows.map Grid.ofRows
private theorem box27516_0_gram13_right_eq : splitChild? row27516Orientation.signs box27516_0_gram13_run0 0 0 1 9 (121136604535053) true = box27516_0_gram13_right := by decide +kernel

private def box27516_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram13_left.bind (run row27516Orientation.signs 8 0x70626094769140312160719443919031))).map Grid.toRows)
private def box27516_0_gram14_run0 : Option (Grid 12) := box27516_0_gram14_run0Rows.map Grid.ofRows
private theorem box27516_0_gram14_run0_eq : (box27516_0_gram13_left.bind (run row27516Orientation.signs 8 0x70626094769140312160719443919031)) = box27516_0_gram14_run0 := by decide +kernel

private theorem box27516_0_gram14_run : box27516_0_gram13_left.bind (run row27516Orientation.signs 8 0x70626094769140312160719443919031) = box27516_0_gram14_run0 :=
  box27516_0_gram14_run0_eq

private def box27516_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram14_run0 0 0 5 9 (-123638329741903) false).map Grid.toRows)
private def box27516_0_gram14_left : Option (Grid 12) := box27516_0_gram14_leftRows.map Grid.ofRows
private theorem box27516_0_gram14_left_eq : splitChild? row27516Orientation.signs box27516_0_gram14_run0 0 0 5 9 (-123638329741903) false = box27516_0_gram14_left := by decide +kernel

private def box27516_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram14_run0 0 0 5 9 (-123638329741903) true).map Grid.toRows)
private def box27516_0_gram14_right : Option (Grid 12) := box27516_0_gram14_rightRows.map Grid.ofRows
private theorem box27516_0_gram14_right_eq : splitChild? row27516Orientation.signs box27516_0_gram14_run0 0 0 5 9 (-123638329741903) true = box27516_0_gram14_right := by decide +kernel

private def box27516_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_0_gram15_run0 : Option (Grid 12) := box27516_0_gram15_run0Rows.map Grid.ofRows
private theorem box27516_0_gram15_run0_eq : (box27516_0_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_0_gram15_run0 := by decide +kernel

private theorem box27516_0_gram15_run : box27516_0_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_0_gram15_run0 :=
  box27516_0_gram15_run0_eq

def box27516_0_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_0_gram15_checked : box27516_0_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram15_run (by decide +kernel)

private def box27516_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195))).map Grid.toRows)
private def box27516_0_gram16_run0 : Option (Grid 12) := box27516_0_gram16_run0Rows.map Grid.ofRows
private theorem box27516_0_gram16_run0_eq : (box27516_0_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195)) = box27516_0_gram16_run0 := by decide +kernel

private theorem box27516_0_gram16_run : box27516_0_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195) = box27516_0_gram16_run0 :=
  box27516_0_gram16_run0_eq

private def box27516_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram16_run0 0 0 1 9 (108353917771529) false).map Grid.toRows)
private def box27516_0_gram16_left : Option (Grid 12) := box27516_0_gram16_leftRows.map Grid.ofRows
private theorem box27516_0_gram16_left_eq : splitChild? row27516Orientation.signs box27516_0_gram16_run0 0 0 1 9 (108353917771529) false = box27516_0_gram16_left := by decide +kernel

private def box27516_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram16_run0 0 0 1 9 (108353917771529) true).map Grid.toRows)
private def box27516_0_gram16_right : Option (Grid 12) := box27516_0_gram16_rightRows.map Grid.ofRows
private theorem box27516_0_gram16_right_eq : splitChild? row27516Orientation.signs box27516_0_gram16_run0 0 0 1 9 (108353917771529) true = box27516_0_gram16_right := by decide +kernel

private def box27516_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram16_left.bind (run row27516Orientation.signs 32 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740874082306120851032106094a054706276918091403171902160b2105210b0956394609484938193b093a083b453706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_0_gram17_run0 : Option (Grid 12) := box27516_0_gram17_run0Rows.map Grid.ofRows
private theorem box27516_0_gram17_run0_eq : (box27516_0_gram16_left.bind (run row27516Orientation.signs 32 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740874082306120851032106094a054706276918091403171902160b2105210b0956394609484938193b093a083b453706276915491439180915091964190317190)) = box27516_0_gram17_run0 := by decide +kernel

private def box27516_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram17_run0.bind (run row27516Orientation.signs 32 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740))).map Grid.toRows)
private def box27516_0_gram17_run32 : Option (Grid 12) := box27516_0_gram17_run32Rows.map Grid.ofRows
private theorem box27516_0_gram17_run32_eq : (box27516_0_gram17_run0.bind (run row27516Orientation.signs 32 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740)) = box27516_0_gram17_run32 := by decide +kernel

private def box27516_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram17_run32.bind (run row27516Orientation.signs 5 0x93a8a9b5ba73b763b753))).map Grid.toRows)
private def box27516_0_gram17_run64 : Option (Grid 12) := box27516_0_gram17_run64Rows.map Grid.ofRows
private theorem box27516_0_gram17_run64_eq : (box27516_0_gram17_run32.bind (run row27516Orientation.signs 5 0x93a8a9b5ba73b763b753)) = box27516_0_gram17_run64 := by decide +kernel

private theorem box27516_0_gram17_run : box27516_0_gram16_left.bind (run row27516Orientation.signs 69 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740874082306120851032106094a054706276918091403171902160b2105210b0956394609484938193b093a083b453706276915491439180915091964190317190) = box27516_0_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 37 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740874082306120851032106094a054706276918091403171902160b2105210b0956394609484938193b093a083b453706276915491439180915091964190317190 box27516_0_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 5 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740 box27516_0_gram17_run32_eq (box27516_0_gram17_run64_eq))

def box27516_0_gram17 : Tree 12 := .close 69 0x93a8a9b5ba73b763b753b7626352b26152617341759071902190974092306120321075a873a8a39892b66394609465b3637270627691b26187419641734171902180a9708270b7409740874082306120851032106094a054706276918091403171902160b2105210b0956394609484938193b093a083b453706276915491439180915091964190317190
private theorem box27516_0_gram17_checked : box27516_0_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram17_run (by decide +kernel)

private def box27516_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_0_gram18_run0 : Option (Grid 12) := box27516_0_gram18_run0Rows.map Grid.ofRows
private theorem box27516_0_gram18_run0_eq : (box27516_0_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_0_gram18_run0 := by decide +kernel

private theorem box27516_0_gram18_run : box27516_0_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_0_gram18_run0 :=
  box27516_0_gram18_run0_eq

def box27516_0_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_0_gram18_checked : box27516_0_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram18_run (by decide +kernel)

def box27516_0_gram16 : Tree 12 := .split 2 0x65b1b195 1 9 (108353917771529) box27516_0_gram17 box27516_0_gram18
private theorem box27516_0_gram16_checked : box27516_0_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram16_run box27516_0_gram16_left_eq box27516_0_gram16_right_eq box27516_0_gram17_checked box27516_0_gram18_checked

def box27516_0_gram14 : Tree 12 := .split 8 0x70626094769140312160719443919031 5 9 (-123638329741903) box27516_0_gram15 box27516_0_gram16
private theorem box27516_0_gram14_checked : box27516_0_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram14_run box27516_0_gram14_left_eq box27516_0_gram14_right_eq box27516_0_gram15_checked box27516_0_gram16_checked

private def box27516_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_0_gram19_run0 : Option (Grid 12) := box27516_0_gram19_run0Rows.map Grid.ofRows
private theorem box27516_0_gram19_run0_eq : (box27516_0_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_0_gram19_run0 := by decide +kernel

private theorem box27516_0_gram19_run : box27516_0_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_0_gram19_run0 :=
  box27516_0_gram19_run0_eq

def box27516_0_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_0_gram19_checked : box27516_0_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram19_run (by decide +kernel)

def box27516_0_gram13 : Tree 12 := .split 1 0x96b1 1 9 (121136604535053) box27516_0_gram14 box27516_0_gram19
private theorem box27516_0_gram13_checked : box27516_0_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram13_run box27516_0_gram13_left_eq box27516_0_gram13_right_eq box27516_0_gram14_checked box27516_0_gram19_checked

def box27516_0_gram1 : Tree 12 := .split 0 0x0 1 9 (95571231008005) box27516_0_gram2 box27516_0_gram13
theorem box27516_0_gram1_checked : box27516_0_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram1_run box27516_0_gram1_left_eq box27516_0_gram1_right_eq box27516_0_gram2_checked box27516_0_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
