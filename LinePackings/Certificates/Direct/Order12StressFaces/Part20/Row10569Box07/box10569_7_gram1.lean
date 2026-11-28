module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.Bounds

/-! # Gram checks for row 10569 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram0_left.bind (run row10569Orientation.signs 27 0x403143104031438040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_7_gram1_run0 : Option (Grid 12) := box10569_7_gram1_run0Rows.map Grid.ofRows
private theorem box10569_7_gram1_run0_eq : (box10569_7_gram0_left.bind (run row10569Orientation.signs 27 0x403143104031438040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10569_7_gram1_run0 := by decide +kernel

private theorem box10569_7_gram1_run : box10569_7_gram0_left.bind (run row10569Orientation.signs 27 0x403143104031438040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10569_7_gram1_run0 :=
  box10569_7_gram1_run0_eq

private def box10569_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram1_run0 0 0 7 8 (81129499215366) false).map Grid.toRows)
private def box10569_7_gram1_left : Option (Grid 12) := box10569_7_gram1_leftRows.map Grid.ofRows
private theorem box10569_7_gram1_left_eq : splitChild? row10569Orientation.signs box10569_7_gram1_run0 0 0 7 8 (81129499215366) false = box10569_7_gram1_left := by decide +kernel

private def box10569_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram1_run0 0 0 7 8 (81129499215366) true).map Grid.toRows)
private def box10569_7_gram1_right : Option (Grid 12) := box10569_7_gram1_rightRows.map Grid.ofRows
private theorem box10569_7_gram1_right_eq : splitChild? row10569Orientation.signs box10569_7_gram1_run0 0 0 7 8 (81129499215366) true = box10569_7_gram1_right := by decide +kernel

private def box10569_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_7_gram2_run0 : Option (Grid 12) := box10569_7_gram2_run0Rows.map Grid.ofRows
private theorem box10569_7_gram2_run0_eq : (box10569_7_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874)) = box10569_7_gram2_run0 := by decide +kernel

private theorem box10569_7_gram2_run : box10569_7_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874) = box10569_7_gram2_run0 :=
  box10569_7_gram2_run0_eq

def box10569_7_gram2 : Tree 12 := .close 8 0xb29692b5b295b9849874b4a898a7a874
private theorem box10569_7_gram2_checked : box10569_7_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram2_run (by decide +kernel)

private def box10569_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram1_right.bind (run row10569Orientation.signs 10 0x87a3a38787a3a38787a3a38787a3987481744310))).map Grid.toRows)
private def box10569_7_gram3_run0 : Option (Grid 12) := box10569_7_gram3_run0Rows.map Grid.ofRows
private theorem box10569_7_gram3_run0_eq : (box10569_7_gram1_right.bind (run row10569Orientation.signs 10 0x87a3a38787a3a38787a3a38787a3987481744310)) = box10569_7_gram3_run0 := by decide +kernel

private theorem box10569_7_gram3_run : box10569_7_gram1_right.bind (run row10569Orientation.signs 10 0x87a3a38787a3a38787a3a38787a3987481744310) = box10569_7_gram3_run0 :=
  box10569_7_gram3_run0_eq

private def box10569_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram3_run0 0 0 4 11 (-160344178163677) false).map Grid.toRows)
private def box10569_7_gram3_left : Option (Grid 12) := box10569_7_gram3_leftRows.map Grid.ofRows
private theorem box10569_7_gram3_left_eq : splitChild? row10569Orientation.signs box10569_7_gram3_run0 0 0 4 11 (-160344178163677) false = box10569_7_gram3_left := by decide +kernel

private def box10569_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram3_run0 0 0 4 11 (-160344178163677) true).map Grid.toRows)
private def box10569_7_gram3_right : Option (Grid 12) := box10569_7_gram3_rightRows.map Grid.ofRows
private theorem box10569_7_gram3_right_eq : splitChild? row10569Orientation.signs box10569_7_gram3_run0 0 0 4 11 (-160344178163677) true = box10569_7_gram3_right := by decide +kernel

private def box10569_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram3_left.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8b384403186a04380854043b8b096a08690a4b3845062403186a0438081ba43b860a86594b384b174b741403186ba85ba64ba54ba43b8b7a4ba94b984b384b184))).map Grid.toRows)
private def box10569_7_gram4_run0 : Option (Grid 12) := box10569_7_gram4_run0Rows.map Grid.ofRows
private theorem box10569_7_gram4_run0_eq : (box10569_7_gram3_left.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8b384403186a04380854043b8b096a08690a4b3845062403186a0438081ba43b860a86594b384b174b741403186ba85ba64ba54ba43b8b7a4ba94b984b384b184)) = box10569_7_gram4_run0 := by decide +kernel

private def box10569_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram4_run0.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8))).map Grid.toRows)
private def box10569_7_gram4_run32 : Option (Grid 12) := box10569_7_gram4_run32Rows.map Grid.ofRows
private theorem box10569_7_gram4_run32_eq : (box10569_7_gram4_run0.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8)) = box10569_7_gram4_run32 := by decide +kernel

private def box10569_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram4_run32.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b8))).map Grid.toRows)
private def box10569_7_gram4_run64 : Option (Grid 12) := box10569_7_gram4_run64Rows.map Grid.ofRows
private theorem box10569_7_gram4_run64_eq : (box10569_7_gram4_run32.bind (run row10569Orientation.signs 32 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b8)) = box10569_7_gram4_run64 := by decide +kernel

private def box10569_7_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram4_run64.bind (run row10569Orientation.signs 3 0x54b843b875a4))).map Grid.toRows)
private def box10569_7_gram4_run96 : Option (Grid 12) := box10569_7_gram4_run96Rows.map Grid.ofRows
private theorem box10569_7_gram4_run96_eq : (box10569_7_gram4_run64.bind (run row10569Orientation.signs 3 0x54b843b875a4)) = box10569_7_gram4_run96 := by decide +kernel

private theorem box10569_7_gram4_run : box10569_7_gram3_left.bind (run row10569Orientation.signs 99 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8b384403186a04380854043b8b096a08690a4b3845062403186a0438081ba43b860a86594b384b174b741403186ba85ba64ba54ba43b8b7a4ba94b984b384b184) = box10569_7_gram4_run96 :=
  run_from_eq row10569Orientation.signs 32 67 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8b384403186a04380854043b8b096a08690a4b3845062403186a0438081ba43b860a86594b384b174b741403186ba85ba64ba54ba43b8b7a4ba94b984b384b184 box10569_7_gram4_run0_eq (run_from_eq row10569Orientation.signs 32 35 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8 box10569_7_gram4_run32_eq (run_from_eq row10569Orientation.signs 32 3 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b8 box10569_7_gram4_run64_eq (box10569_7_gram4_run96_eq)))

private def box10569_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram4_run96 0 0 7 8 (108684604169854) false).map Grid.toRows)
private def box10569_7_gram4_left : Option (Grid 12) := box10569_7_gram4_leftRows.map Grid.ofRows
private theorem box10569_7_gram4_left_eq : splitChild? row10569Orientation.signs box10569_7_gram4_run96 0 0 7 8 (108684604169854) false = box10569_7_gram4_left := by decide +kernel

private def box10569_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram4_run96 0 0 7 8 (108684604169854) true).map Grid.toRows)
private def box10569_7_gram4_right : Option (Grid 12) := box10569_7_gram4_rightRows.map Grid.ofRows
private theorem box10569_7_gram4_right_eq : splitChild? row10569Orientation.signs box10569_7_gram4_run96 0 0 7 8 (108684604169854) true = box10569_7_gram4_right := by decide +kernel

private def box10569_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874))).map Grid.toRows)
private def box10569_7_gram5_run0 : Option (Grid 12) := box10569_7_gram5_run0Rows.map Grid.ofRows
private theorem box10569_7_gram5_run0_eq : (box10569_7_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874)) = box10569_7_gram5_run0 := by decide +kernel

private theorem box10569_7_gram5_run : box10569_7_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874) = box10569_7_gram5_run0 :=
  box10569_7_gram5_run0_eq

def box10569_7_gram5 : Tree 12 := .close 4 0xba87ba84b784a874
private theorem box10569_7_gram5_checked : box10569_7_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram5_run (by decide +kernel)

private def box10569_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram4_right.bind (run row10569Orientation.signs 32 0xb0626052b27165802150854072302130321086ba85ba80ba54b8b7a8b1a8b0a860a8a0b6ba84b084a1745174725470547183a8735062b052425140314380425021508540))).map Grid.toRows)
private def box10569_7_gram6_run0 : Option (Grid 12) := box10569_7_gram6_run0Rows.map Grid.ofRows
private theorem box10569_7_gram6_run0_eq : (box10569_7_gram4_right.bind (run row10569Orientation.signs 32 0xb0626052b27165802150854072302130321086ba85ba80ba54b8b7a8b1a8b0a860a8a0b6ba84b084a1745174725470547183a8735062b052425140314380425021508540)) = box10569_7_gram6_run0 := by decide +kernel

private def box10569_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram6_run0.bind (run row10569Orientation.signs 2 0xb0626052))).map Grid.toRows)
private def box10569_7_gram6_run32 : Option (Grid 12) := box10569_7_gram6_run32Rows.map Grid.ofRows
private theorem box10569_7_gram6_run32_eq : (box10569_7_gram6_run0.bind (run row10569Orientation.signs 2 0xb0626052)) = box10569_7_gram6_run32 := by decide +kernel

private theorem box10569_7_gram6_run : box10569_7_gram4_right.bind (run row10569Orientation.signs 34 0xb0626052b27165802150854072302130321086ba85ba80ba54b8b7a8b1a8b0a860a8a0b6ba84b084a1745174725470547183a8735062b052425140314380425021508540) = box10569_7_gram6_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0xb0626052b27165802150854072302130321086ba85ba80ba54b8b7a8b1a8b0a860a8a0b6ba84b084a1745174725470547183a8735062b052425140314380425021508540 box10569_7_gram6_run0_eq (box10569_7_gram6_run32_eq)

def box10569_7_gram6 : Tree 12 := .close 34 0xb0626052b27165802150854072302130321086ba85ba80ba54b8b7a8b1a8b0a860a8a0b6ba84b084a1745174725470547183a8735062b052425140314380425021508540
private theorem box10569_7_gram6_checked : box10569_7_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram6_run (by decide +kernel)

def box10569_7_gram4 : Tree 12 := .split 99 0x54b843b875a451a46594b38451745062854054b843b875a46594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b384506240314380854054b843b86594b38440314380854054b843b8b384403186a04380854043b8b096a08690a4b3845062403186a0438081ba43b860a86594b384b174b741403186ba85ba64ba54ba43b8b7a4ba94b984b384b184 7 8 (108684604169854) box10569_7_gram5 box10569_7_gram6
private theorem box10569_7_gram4_checked : box10569_7_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram4_run box10569_7_gram4_left_eq box10569_7_gram4_right_eq box10569_7_gram5_checked box10569_7_gram6_checked

private theorem box10569_7_gram7_run : box10569_7_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_7_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_7_gram3_right

private def box10569_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram3_right 0 0 7 8 (108684604169854) false).map Grid.toRows)
private def box10569_7_gram7_left : Option (Grid 12) := box10569_7_gram7_leftRows.map Grid.ofRows
private theorem box10569_7_gram7_left_eq : splitChild? row10569Orientation.signs box10569_7_gram3_right 0 0 7 8 (108684604169854) false = box10569_7_gram7_left := by decide +kernel

private def box10569_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram3_right 0 0 7 8 (108684604169854) true).map Grid.toRows)
private def box10569_7_gram7_right : Option (Grid 12) := box10569_7_gram7_rightRows.map Grid.ofRows
private theorem box10569_7_gram7_right_eq : splitChild? row10569Orientation.signs box10569_7_gram3_right 0 0 7 8 (108684604169854) true = box10569_7_gram7_right := by decide +kernel

private def box10569_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram7_left.bind (run row10569Orientation.signs 20 0x312032ba21b9b9a8b3a8a387a2b692b6b29692b5b295ba94a894b9849874b9a898a7b184a8748174))).map Grid.toRows)
private def box10569_7_gram8_run0 : Option (Grid 12) := box10569_7_gram8_run0Rows.map Grid.ofRows
private theorem box10569_7_gram8_run0_eq : (box10569_7_gram7_left.bind (run row10569Orientation.signs 20 0x312032ba21b9b9a8b3a8a387a2b692b6b29692b5b295ba94a894b9849874b9a898a7b184a8748174)) = box10569_7_gram8_run0 := by decide +kernel

private theorem box10569_7_gram8_run : box10569_7_gram7_left.bind (run row10569Orientation.signs 20 0x312032ba21b9b9a8b3a8a387a2b692b6b29692b5b295ba94a894b9849874b9a898a7b184a8748174) = box10569_7_gram8_run0 :=
  box10569_7_gram8_run0_eq

def box10569_7_gram8 : Tree 12 := .close 20 0x312032ba21b9b9a8b3a8a387a2b692b6b29692b5b295ba94a894b9849874b9a898a7b184a8748174
private theorem box10569_7_gram8_checked : box10569_7_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram8_run (by decide +kernel)

private def box10569_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram7_right.bind (run row10569Orientation.signs 32 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397a874817487a37183a0414031431093a893a7a397439791a490a4a874a174817487a3403143a993a893a7a387b0a6a87487a37183632060a8a38798748174a873))).map Grid.toRows)
private def box10569_7_gram9_run0 : Option (Grid 12) := box10569_7_gram9_run0Rows.map Grid.ofRows
private theorem box10569_7_gram9_run0_eq : (box10569_7_gram7_right.bind (run row10569Orientation.signs 32 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397a874817487a37183a0414031431093a893a7a397439791a490a4a874a174817487a3403143a993a893a7a387b0a6a87487a37183632060a8a38798748174a873)) = box10569_7_gram9_run0 := by decide +kernel

private def box10569_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram9_run0.bind (run row10569Orientation.signs 32 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397))).map Grid.toRows)
private def box10569_7_gram9_run32 : Option (Grid 12) := box10569_7_gram9_run32Rows.map Grid.ofRows
private theorem box10569_7_gram9_run32_eq : (box10569_7_gram9_run0.bind (run row10569Orientation.signs 32 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397)) = box10569_7_gram9_run32 := by decide +kernel

private def box10569_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram9_run32.bind (run row10569Orientation.signs 3 0x64b893a7a397))).map Grid.toRows)
private def box10569_7_gram9_run64 : Option (Grid 12) := box10569_7_gram9_run64Rows.map Grid.ofRows
private theorem box10569_7_gram9_run64_eq : (box10569_7_gram9_run32.bind (run row10569Orientation.signs 3 0x64b893a7a397)) = box10569_7_gram9_run64 := by decide +kernel

private theorem box10569_7_gram9_run : box10569_7_gram7_right.bind (run row10569Orientation.signs 67 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397a874817487a37183a0414031431093a893a7a397439791a490a4a874a174817487a3403143a993a893a7a387b0a6a87487a37183632060a8a38798748174a873) = box10569_7_gram9_run64 :=
  run_from_eq row10569Orientation.signs 32 35 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397a874817487a37183a0414031431093a893a7a397439791a490a4a874a174817487a3403143a993a893a7a387b0a6a87487a37183632060a8a38798748174a873 box10569_7_gram9_run0_eq (run_from_eq row10569Orientation.signs 32 3 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397 box10569_7_gram9_run32_eq (box10569_7_gram9_run64_eq))

private def box10569_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram9_run64 0 0 4 11 (-137144582048528) false).map Grid.toRows)
private def box10569_7_gram9_left : Option (Grid 12) := box10569_7_gram9_leftRows.map Grid.ofRows
private theorem box10569_7_gram9_left_eq : splitChild? row10569Orientation.signs box10569_7_gram9_run64 0 0 4 11 (-137144582048528) false = box10569_7_gram9_left := by decide +kernel

private def box10569_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram9_run64 0 0 4 11 (-137144582048528) true).map Grid.toRows)
private def box10569_7_gram9_right : Option (Grid 12) := box10569_7_gram9_rightRows.map Grid.ofRows
private theorem box10569_7_gram9_right_eq : splitChild? row10569Orientation.signs box10569_7_gram9_run64 0 0 4 11 (-137144582048528) true = box10569_7_gram9_right := by decide +kernel

private def box10569_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram9_left.bind (run row10569Orientation.signs 8 0x40b8b096b9a490a4b984b08498a39031))).map Grid.toRows)
private def box10569_7_gram10_run0 : Option (Grid 12) := box10569_7_gram10_run0Rows.map Grid.ofRows
private theorem box10569_7_gram10_run0_eq : (box10569_7_gram9_left.bind (run row10569Orientation.signs 8 0x40b8b096b9a490a4b984b08498a39031)) = box10569_7_gram10_run0 := by decide +kernel

private theorem box10569_7_gram10_run : box10569_7_gram9_left.bind (run row10569Orientation.signs 8 0x40b8b096b9a490a4b984b08498a39031) = box10569_7_gram10_run0 :=
  box10569_7_gram10_run0_eq

def box10569_7_gram10 : Tree 12 := .close 8 0x40b8b096b9a490a4b984b08498a39031
private theorem box10569_7_gram10_checked : box10569_7_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram10_run (by decide +kernel)

private def box10569_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram9_right.bind (run row10569Orientation.signs 32 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a860a893a7a397439791a490a4ba94b984a874a1748174a07498a387a37183708390314031431086ba93a893a7a397439786b491a4ba94b984a874817498a387a3))).map Grid.toRows)
private def box10569_7_gram11_run0 : Option (Grid 12) := box10569_7_gram11_run0Rows.map Grid.ofRows
private theorem box10569_7_gram11_run0_eq : (box10569_7_gram9_right.bind (run row10569Orientation.signs 32 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a860a893a7a397439791a490a4ba94b984a874a1748174a07498a387a37183708390314031431086ba93a893a7a397439786b491a4ba94b984a874817498a387a3)) = box10569_7_gram11_run0 := by decide +kernel

private def box10569_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram11_run0.bind (run row10569Orientation.signs 32 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a8))).map Grid.toRows)
private def box10569_7_gram11_run32 : Option (Grid 12) := box10569_7_gram11_run32Rows.map Grid.ofRows
private theorem box10569_7_gram11_run32_eq : (box10569_7_gram11_run0.bind (run row10569Orientation.signs 32 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a8)) = box10569_7_gram11_run32 := by decide +kernel

private def box10569_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram11_run32.bind (run row10569Orientation.signs 4 0x40b8b062b291b271))).map Grid.toRows)
private def box10569_7_gram11_run64 : Option (Grid 12) := box10569_7_gram11_run64Rows.map Grid.ofRows
private theorem box10569_7_gram11_run64_eq : (box10569_7_gram11_run32.bind (run row10569Orientation.signs 4 0x40b8b062b291b271)) = box10569_7_gram11_run64 := by decide +kernel

private theorem box10569_7_gram11_run : box10569_7_gram9_right.bind (run row10569Orientation.signs 68 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a860a893a7a397439791a490a4ba94b984a874a1748174a07498a387a37183708390314031431086ba93a893a7a397439786b491a4ba94b984a874817498a387a3) = box10569_7_gram11_run64 :=
  run_from_eq row10569Orientation.signs 32 36 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a860a893a7a397439791a490a4ba94b984a874a1748174a07498a387a37183708390314031431086ba93a893a7a397439786b491a4ba94b984a874817498a387a3 box10569_7_gram11_run0_eq (run_from_eq row10569Orientation.signs 32 4 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a8 box10569_7_gram11_run32_eq (box10569_7_gram11_run64_eq))

def box10569_7_gram11 : Tree 12 := .close 68 0x40b8b062b291b271b741729072302130b184817492637043639032909230431093a863a860a893a7a39790a471839263a0419031403186a0639032909230431086bab7a893a863a860a893a7a397439791a490a4ba94b984a874a1748174a07498a387a37183708390314031431086ba93a893a7a397439786b491a4ba94b984a874817498a387a3
private theorem box10569_7_gram11_checked : box10569_7_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram11_run (by decide +kernel)

def box10569_7_gram9 : Tree 12 := .split 67 0x64b893a7a39786a093a893a7a397a874a07487a37083a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a39743974031431093a870a893a7a3974397a874817487a37183a0414031431093a893a7a397439791a490a4a874a174817487a3403143a993a893a7a387b0a6a87487a37183632060a8a38798748174a873 4 11 (-137144582048528) box10569_7_gram10 box10569_7_gram11
private theorem box10569_7_gram9_checked : box10569_7_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram9_run box10569_7_gram9_left_eq box10569_7_gram9_right_eq box10569_7_gram10_checked box10569_7_gram11_checked

def box10569_7_gram7 : Tree 12 := .split 0 0x0 7 8 (108684604169854) box10569_7_gram8 box10569_7_gram9
private theorem box10569_7_gram7_checked : box10569_7_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram7_run box10569_7_gram7_left_eq box10569_7_gram7_right_eq box10569_7_gram8_checked box10569_7_gram9_checked

def box10569_7_gram3 : Tree 12 := .split 10 0x87a3a38787a3a38787a3a38787a3987481744310 4 11 (-160344178163677) box10569_7_gram4 box10569_7_gram7
private theorem box10569_7_gram3_checked : box10569_7_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram3_run box10569_7_gram3_left_eq box10569_7_gram3_right_eq box10569_7_gram4_checked box10569_7_gram7_checked

def box10569_7_gram1 : Tree 12 := .split 27 0x403143104031438040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 7 8 (81129499215366) box10569_7_gram2 box10569_7_gram3
theorem box10569_7_gram1_checked : box10569_7_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram1_run box10569_7_gram1_left_eq box10569_7_gram1_right_eq box10569_7_gram2_checked box10569_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
