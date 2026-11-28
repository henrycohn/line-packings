module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26070_1_start : Option (Grid 12) := box26070_1_startRows.map Grid.ofRows
private theorem box26070_1_start_eq : (some (angleStart row26070Pattern row26070Cuts (204526754952379, 204896190859312))) = box26070_1_start := by decide +kernel

private def box26070_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_start.bind (run row26070Orientation.signs 12 0xa395a194a98482735073b753408195713271954154314380))).map Grid.toRows)
private def box26070_1_gram0_run0 : Option (Grid 12) := box26070_1_gram0_run0Rows.map Grid.ofRows
private theorem box26070_1_gram0_run0_eq : (box26070_1_start.bind (run row26070Orientation.signs 12 0xa395a194a98482735073b753408195713271954154314380)) = box26070_1_gram0_run0 := by decide +kernel

private theorem box26070_1_gram0_run : box26070_1_start.bind (run row26070Orientation.signs 12 0xa395a194a98482735073b753408195713271954154314380) = box26070_1_gram0_run0 :=
  box26070_1_gram0_run0_eq

private def box26070_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram0_run0 0 0 3 10 (-94363999439849) false).map Grid.toRows)
private def box26070_1_gram0_left : Option (Grid 12) := box26070_1_gram0_leftRows.map Grid.ofRows
private theorem box26070_1_gram0_left_eq : splitChild? row26070Orientation.signs box26070_1_gram0_run0 0 0 3 10 (-94363999439849) false = box26070_1_gram0_left := by decide +kernel

private def box26070_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram0_run0 0 0 3 10 (-94363999439849) true).map Grid.toRows)
private def box26070_1_gram0_right : Option (Grid 12) := box26070_1_gram0_rightRows.map Grid.ofRows
private theorem box26070_1_gram0_right_eq : splitChild? row26070Orientation.signs box26070_1_gram0_run0 0 0 3 10 (-94363999439849) true = box26070_1_gram0_right := by decide +kernel

private def box26070_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram0_left.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a3819397838073408184a0a390a94098402130321070a987a3a07380734081327184a0a390a9402130321087a3a073327121303210a39595a3a093ba53327121303210))).map Grid.toRows)
private def box26070_1_gram1_run0 : Option (Grid 12) := box26070_1_gram1_run0Rows.map Grid.ofRows
private theorem box26070_1_gram1_run0_eq : (box26070_1_gram0_left.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a3819397838073408184a0a390a94098402130321070a987a3a07380734081327184a0a390a9402130321087a3a073327121303210a39595a3a093ba53327121303210)) = box26070_1_gram1_run0 := by decide +kernel

private def box26070_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram1_run0.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a38193))).map Grid.toRows)
private def box26070_1_gram1_run32 : Option (Grid 12) := box26070_1_gram1_run32Rows.map Grid.ofRows
private theorem box26070_1_gram1_run32_eq : (box26070_1_gram1_run0.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a38193)) = box26070_1_gram1_run32 := by decide +kernel

private def box26070_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram1_run32.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940))).map Grid.toRows)
private def box26070_1_gram1_run64 : Option (Grid 12) := box26070_1_gram1_run64Rows.map Grid.ofRows
private theorem box26070_1_gram1_run64_eq : (box26070_1_gram1_run32.bind (run row26070Orientation.signs 32 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940)) = box26070_1_gram1_run64 := by decide +kernel

private def box26070_1_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram1_run64.bind (run row26070Orientation.signs 29 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8))).map Grid.toRows)
private def box26070_1_gram1_run96 : Option (Grid 12) := box26070_1_gram1_run96Rows.map Grid.ofRows
private theorem box26070_1_gram1_run96_eq : (box26070_1_gram1_run64.bind (run row26070Orientation.signs 29 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8)) = box26070_1_gram1_run96 := by decide +kernel

private theorem box26070_1_gram1_run : box26070_1_gram0_left.bind (run row26070Orientation.signs 125 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a3819397838073408184a0a390a94098402130321070a987a3a07380734081327184a0a390a9402130321087a3a073327121303210a39595a3a093ba53327121303210) = box26070_1_gram1_run96 :=
  run_from_eq row26070Orientation.signs 32 93 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a3819397838073408184a0a390a94098402130321070a987a3a07380734081327184a0a390a9402130321087a3a073327121303210a39595a3a093ba53327121303210 box26070_1_gram1_run0_eq (run_from_eq row26070Orientation.signs 32 61 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a38193 box26070_1_gram1_run32_eq (run_from_eq row26070Orientation.signs 32 29 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940 box26070_1_gram1_run64_eq (box26070_1_gram1_run96_eq)))

def box26070_1_gram1 : Tree 12 := .close 125 0x21b8b296b975b175b72192a0a290a94075a9a297a097b2969276b9a5b1a595a381939783769240819571b271827192a0a390a940984075a9b7a8a297a197a0979276b1a587a395a3819397839173807376924081927184a0a390a9409840a197a097927687a3819397839173807376924081927184a0a390a940984070a9a09787a3819397838073408184a0a390a9409840213070a9a09787a38193978380734081327184a0a390a94098402130321070a9a097927687a3819397838073408184a0a390a94098402130321070a987a3a07380734081327184a0a390a9402130321087a3a073327121303210a39595a3a093ba53327121303210
private theorem box26070_1_gram1_checked : box26070_1_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box26070_1_gram1_run (by decide +kernel)

private def box26070_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram0_right.bind (run row26070Orientation.signs 20 0x2130a197327132108271a94021303210a09732712130321032712130321087a3a083327121303210))).map Grid.toRows)
private def box26070_1_gram2_run0 : Option (Grid 12) := box26070_1_gram2_run0Rows.map Grid.ofRows
private theorem box26070_1_gram2_run0_eq : (box26070_1_gram0_right.bind (run row26070Orientation.signs 20 0x2130a197327132108271a94021303210a09732712130321032712130321087a3a083327121303210)) = box26070_1_gram2_run0 := by decide +kernel

private theorem box26070_1_gram2_run : box26070_1_gram0_right.bind (run row26070Orientation.signs 20 0x2130a197327132108271a94021303210a09732712130321032712130321087a3a083327121303210) = box26070_1_gram2_run0 :=
  box26070_1_gram2_run0_eq

private def box26070_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram2_run0 0 0 1 10 (108316947819729) false).map Grid.toRows)
private def box26070_1_gram2_left : Option (Grid 12) := box26070_1_gram2_leftRows.map Grid.ofRows
private theorem box26070_1_gram2_left_eq : splitChild? row26070Orientation.signs box26070_1_gram2_run0 0 0 1 10 (108316947819729) false = box26070_1_gram2_left := by decide +kernel

private def box26070_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram2_run0 0 0 1 10 (108316947819729) true).map Grid.toRows)
private def box26070_1_gram2_right : Option (Grid 12) := box26070_1_gram2_rightRows.map Grid.ofRows
private theorem box26070_1_gram2_right_eq : splitChild? row26070Orientation.signs box26070_1_gram2_run0 0 0 1 10 (108316947819729) true = box26070_1_gram2_right := by decide +kernel

private def box26070_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram2_left.bind (run row26070Orientation.signs 32 0xa197a097a940a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a940a051a197a940a051a197a940a051))).map Grid.toRows)
private def box26070_1_gram3_run0 : Option (Grid 12) := box26070_1_gram3_run0Rows.map Grid.ofRows
private theorem box26070_1_gram3_run0_eq : (box26070_1_gram2_left.bind (run row26070Orientation.signs 32 0xa197a097a940a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a940a051a197a940a051a197a940a051)) = box26070_1_gram3_run0 := by decide +kernel

private theorem box26070_1_gram3_run : box26070_1_gram2_left.bind (run row26070Orientation.signs 32 0xa197a097a940a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a940a051a197a940a051a197a940a051) = box26070_1_gram3_run0 :=
  box26070_1_gram3_run0_eq

private def box26070_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram3_run0 0 0 3 10 (-55058764681868) false).map Grid.toRows)
private def box26070_1_gram3_left : Option (Grid 12) := box26070_1_gram3_leftRows.map Grid.ofRows
private theorem box26070_1_gram3_left_eq : splitChild? row26070Orientation.signs box26070_1_gram3_run0 0 0 3 10 (-55058764681868) false = box26070_1_gram3_left := by decide +kernel

private def box26070_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_1_gram3_run0 0 0 3 10 (-55058764681868) true).map Grid.toRows)
private def box26070_1_gram3_right : Option (Grid 12) := box26070_1_gram3_rightRows.map Grid.ofRows
private theorem box26070_1_gram3_right_eq : splitChild? row26070Orientation.signs box26070_1_gram3_run0 0 0 3 10 (-55058764681868) true = box26070_1_gram3_right := by decide +kernel

private def box26070_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram3_left.bind (run row26070Orientation.signs 18 0x30a1a031a197a097917397a1a081a971a9409783a083807387a1a197a081a940a093a073))).map Grid.toRows)
private def box26070_1_gram4_run0 : Option (Grid 12) := box26070_1_gram4_run0Rows.map Grid.ofRows
private theorem box26070_1_gram4_run0_eq : (box26070_1_gram3_left.bind (run row26070Orientation.signs 18 0x30a1a031a197a097917397a1a081a971a9409783a083807387a1a197a081a940a093a073)) = box26070_1_gram4_run0 := by decide +kernel

private theorem box26070_1_gram4_run : box26070_1_gram3_left.bind (run row26070Orientation.signs 18 0x30a1a031a197a097917397a1a081a971a9409783a083807387a1a197a081a940a093a073) = box26070_1_gram4_run0 :=
  box26070_1_gram4_run0_eq

def box26070_1_gram4 : Tree 12 := .close 18 0x30a1a031a197a097917397a1a081a971a9409783a083807387a1a197a081a940a093a073
private theorem box26070_1_gram4_checked : box26070_1_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box26070_1_gram4_run (by decide +kernel)

private def box26070_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram3_right.bind (run row26070Orientation.signs 2 0x30a1a031))).map Grid.toRows)
private def box26070_1_gram5_run0 : Option (Grid 12) := box26070_1_gram5_run0Rows.map Grid.ofRows
private theorem box26070_1_gram5_run0_eq : (box26070_1_gram3_right.bind (run row26070Orientation.signs 2 0x30a1a031)) = box26070_1_gram5_run0 := by decide +kernel

private theorem box26070_1_gram5_run : box26070_1_gram3_right.bind (run row26070Orientation.signs 2 0x30a1a031) = box26070_1_gram5_run0 :=
  box26070_1_gram5_run0_eq

def box26070_1_gram5 : Tree 12 := .close 2 0x30a1a031
private theorem box26070_1_gram5_checked : box26070_1_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box26070_1_gram5_run (by decide +kernel)

def box26070_1_gram3 : Tree 12 := .split 32 0xa197a097a940a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a051a940a197a097a940a051a197a940a051a197a940a051 3 10 (-55058764681868) box26070_1_gram4 box26070_1_gram5
private theorem box26070_1_gram3_checked : box26070_1_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box26070_1_gram3_run box26070_1_gram3_left_eq box26070_1_gram3_right_eq box26070_1_gram4_checked box26070_1_gram5_checked

private def box26070_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_1_gram2_right.bind (run row26070Orientation.signs 13 0x21b8219792b6b2968193b281b9719271b721b7a8b1a591a4ba81))).map Grid.toRows)
private def box26070_1_gram6_run0 : Option (Grid 12) := box26070_1_gram6_run0Rows.map Grid.ofRows
private theorem box26070_1_gram6_run0_eq : (box26070_1_gram2_right.bind (run row26070Orientation.signs 13 0x21b8219792b6b2968193b281b9719271b721b7a8b1a591a4ba81)) = box26070_1_gram6_run0 := by decide +kernel

private theorem box26070_1_gram6_run : box26070_1_gram2_right.bind (run row26070Orientation.signs 13 0x21b8219792b6b2968193b281b9719271b721b7a8b1a591a4ba81) = box26070_1_gram6_run0 :=
  box26070_1_gram6_run0_eq

def box26070_1_gram6 : Tree 12 := .close 13 0x21b8219792b6b2968193b281b9719271b721b7a8b1a591a4ba81
private theorem box26070_1_gram6_checked : box26070_1_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box26070_1_gram6_run (by decide +kernel)

def box26070_1_gram2 : Tree 12 := .split 20 0x2130a197327132108271a94021303210a09732712130321032712130321087a3a083327121303210 1 10 (108316947819729) box26070_1_gram3 box26070_1_gram6
private theorem box26070_1_gram2_checked : box26070_1_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_1_gram2_run box26070_1_gram2_left_eq box26070_1_gram2_right_eq box26070_1_gram3_checked box26070_1_gram6_checked

def box26070_1_gram0 : Tree 12 := .split 12 0xa395a194a98482735073b753408195713271954154314380 3 10 (-94363999439849) box26070_1_gram1 box26070_1_gram2
private theorem box26070_1_gram0_checked : box26070_1_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_1_start = true :=
  Tree.checkToFrom_split_eq box26070_1_gram0_run box26070_1_gram0_left_eq box26070_1_gram0_right_eq box26070_1_gram1_checked box26070_1_gram2_checked

def box26070_1 : CoherenceTree 12 := .box box26070_1_gram0

theorem box26070_1_checked : box26070_1.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26070_1_gram0)
    box26070_1_start_eq box26070_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
