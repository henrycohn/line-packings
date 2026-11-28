module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12431_4_start : Option (Grid 12) := box12431_4_startRows.map Grid.ofRows
private theorem box12431_4_start_eq : (some (angleStart row12431Pattern row12431Cuts (207112806300908, 207482242207841))) = box12431_4_start := by decide +kernel

private def box12431_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_start.bind (run row12431Orientation.signs 7 0xb197a5b461a4a564875321303210))).map Grid.toRows)
private def box12431_4_gram0_run0 : Option (Grid 12) := box12431_4_gram0_run0Rows.map Grid.ofRows
private theorem box12431_4_gram0_run0_eq : (box12431_4_start.bind (run row12431Orientation.signs 7 0xb197a5b461a4a564875321303210)) = box12431_4_gram0_run0 := by decide +kernel

private theorem box12431_4_gram0_run : box12431_4_start.bind (run row12431Orientation.signs 7 0xb197a5b461a4a564875321303210) = box12431_4_gram0_run0 :=
  box12431_4_gram0_run0_eq

private def box12431_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_4_gram0_run0 0 0 5 10 (112960573210077) false).map Grid.toRows)
private def box12431_4_gram0_left : Option (Grid 12) := box12431_4_gram0_leftRows.map Grid.ofRows
private theorem box12431_4_gram0_left_eq : splitChild? row12431Orientation.signs box12431_4_gram0_run0 0 0 5 10 (112960573210077) false = box12431_4_gram0_left := by decide +kernel

private def box12431_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_4_gram0_run0 0 0 5 10 (112960573210077) true).map Grid.toRows)
private def box12431_4_gram0_right : Option (Grid 12) := box12431_4_gram0_rightRows.map Grid.ofRows
private theorem box12431_4_gram0_right_eq : splitChild? row12431Orientation.signs box12431_4_gram0_run0 0 0 5 10 (112960573210077) true = box12431_4_gram0_right := by decide +kernel

private def box12431_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram0_left.bind (run row12431Orientation.signs 32 0x312032a621a6a2b5a39563946152b2712130321065a993b8b1a8b19863a743a7a2762176b1a591a581a5a3956395b975b37576a495a4a354a1546152a57185ba65a993b885b753a751a774a5b3a57695b97551a4a354))).map Grid.toRows)
private def box12431_4_gram1_run0 : Option (Grid 12) := box12431_4_gram1_run0Rows.map Grid.ofRows
private theorem box12431_4_gram1_run0_eq : (box12431_4_gram0_left.bind (run row12431Orientation.signs 32 0x312032a621a6a2b5a39563946152b2712130321065a993b8b1a8b19863a743a7a2762176b1a591a581a5a3956395b975b37576a495a4a354a1546152a57185ba65a993b885b753a751a774a5b3a57695b97551a4a354)) = box12431_4_gram1_run0 := by decide +kernel

private def box12431_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram1_run0.bind (run row12431Orientation.signs 11 0x312032a621a6a2b5a39563946152b2712130321065a9))).map Grid.toRows)
private def box12431_4_gram1_run32 : Option (Grid 12) := box12431_4_gram1_run32Rows.map Grid.ofRows
private theorem box12431_4_gram1_run32_eq : (box12431_4_gram1_run0.bind (run row12431Orientation.signs 11 0x312032a621a6a2b5a39563946152b2712130321065a9)) = box12431_4_gram1_run32 := by decide +kernel

private theorem box12431_4_gram1_run : box12431_4_gram0_left.bind (run row12431Orientation.signs 43 0x312032a621a6a2b5a39563946152b2712130321065a993b8b1a8b19863a743a7a2762176b1a591a581a5a3956395b975b37576a495a4a354a1546152a57185ba65a993b885b753a751a774a5b3a57695b97551a4a354) = box12431_4_gram1_run32 :=
  run_from_eq row12431Orientation.signs 32 11 0x312032a621a6a2b5a39563946152b2712130321065a993b8b1a8b19863a743a7a2762176b1a591a581a5a3956395b975b37576a495a4a354a1546152a57185ba65a993b885b753a751a774a5b3a57695b97551a4a354 box12431_4_gram1_run0_eq (box12431_4_gram1_run32_eq)

def box12431_4_gram1 : Tree 12 := .close 43 0x312032a621a6a2b5a39563946152b2712130321065a993b8b1a8b19863a743a7a2762176b1a591a581a5a3956395b975b37576a495a4a354a1546152a57185ba65a993b885b753a751a774a5b3a57695b97551a4a354
private theorem box12431_4_gram1_checked : box12431_4_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_4_gram1_run (by decide +kernel)

private theorem box12431_4_gram2_run : box12431_4_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_4_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_4_gram0_right

private def box12431_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_4_gram0_right 0 0 5 10 (143178775136977) false).map Grid.toRows)
private def box12431_4_gram2_left : Option (Grid 12) := box12431_4_gram2_leftRows.map Grid.ofRows
private theorem box12431_4_gram2_left_eq : splitChild? row12431Orientation.signs box12431_4_gram0_right 0 0 5 10 (143178775136977) false = box12431_4_gram2_left := by decide +kernel

private def box12431_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_4_gram0_right 0 0 5 10 (143178775136977) true).map Grid.toRows)
private def box12431_4_gram2_right : Option (Grid 12) := box12431_4_gram2_rightRows.map Grid.ofRows
private theorem box12431_4_gram2_right_eq : splitChild? row12431Orientation.signs box12431_4_gram0_right 0 0 5 10 (143178775136977) true = box12431_4_gram2_right := by decide +kernel

private def box12431_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram2_left.bind (run row12431Orientation.signs 17 0x312021a8a2b581a5a895b29582953295b985938585ba85b9ba75b975926595a465a4))).map Grid.toRows)
private def box12431_4_gram3_run0 : Option (Grid 12) := box12431_4_gram3_run0Rows.map Grid.ofRows
private theorem box12431_4_gram3_run0_eq : (box12431_4_gram2_left.bind (run row12431Orientation.signs 17 0x312021a8a2b581a5a895b29582953295b985938585ba85b9ba75b975926595a465a4)) = box12431_4_gram3_run0 := by decide +kernel

private theorem box12431_4_gram3_run : box12431_4_gram2_left.bind (run row12431Orientation.signs 17 0x312021a8a2b581a5a895b29582953295b985938585ba85b9ba75b975926595a465a4) = box12431_4_gram3_run0 :=
  box12431_4_gram3_run0_eq

def box12431_4_gram3 : Tree 12 := .close 17 0x312021a8a2b581a5a895b29582953295b985938585ba85b9ba75b975926595a465a4
private theorem box12431_4_gram3_checked : box12431_4_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_4_gram3_run (by decide +kernel)

private def box12431_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram2_right.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b751a787b58795b6957495b9a4a15482a195b885b751a7b38787b58795b975b475427597a4a15485ba85b9b1a751a774a5b2a574958295ba75b975a27595a465a4))).map Grid.toRows)
private def box12431_4_gram4_run0 : Option (Grid 12) := box12431_4_gram4_run0Rows.map Grid.ofRows
private theorem box12431_4_gram4_run0_eq : (box12431_4_gram2_right.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b751a787b58795b6957495b9a4a15482a195b885b751a7b38787b58795b975b475427597a4a15485ba85b9b1a751a774a5b2a574958295ba75b975a27595a465a4)) = box12431_4_gram4_run0 := by decide +kernel

private def box12431_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram4_run0.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b7))).map Grid.toRows)
private def box12431_4_gram4_run32 : Option (Grid 12) := box12431_4_gram4_run32Rows.map Grid.ofRows
private theorem box12431_4_gram4_run32_eq : (box12431_4_gram4_run0.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b7)) = box12431_4_gram4_run32 := by decide +kernel

private def box12431_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram4_run32.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a121303210))).map Grid.toRows)
private def box12431_4_gram4_run64 : Option (Grid 12) := box12431_4_gram4_run64Rows.map Grid.ofRows
private theorem box12431_4_gram4_run64_eq : (box12431_4_gram4_run32.bind (run row12431Orientation.signs 32 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a121303210)) = box12431_4_gram4_run64 := by decide +kernel

private def box12431_4_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_4_gram4_run64.bind (run row12431Orientation.signs 13 0x96535392658263728562865276a182a19271a861a26121306120))).map Grid.toRows)
private def box12431_4_gram4_run96 : Option (Grid 12) := box12431_4_gram4_run96Rows.map Grid.ofRows
private theorem box12431_4_gram4_run96_eq : (box12431_4_gram4_run64.bind (run row12431Orientation.signs 13 0x96535392658263728562865276a182a19271a861a26121306120)) = box12431_4_gram4_run96 := by decide +kernel

private theorem box12431_4_gram4_run : box12431_4_gram2_right.bind (run row12431Orientation.signs 109 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b751a787b58795b6957495b9a4a15482a195b885b751a7b38787b58795b975b475427597a4a15485ba85b9b1a751a774a5b2a574958295ba75b975a27595a465a4) = box12431_4_gram4_run96 :=
  run_from_eq row12431Orientation.signs 32 77 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b751a787b58795b6957495b9a4a15482a195b885b751a7b38787b58795b975b475427597a4a15485ba85b9b1a751a774a5b2a574958295ba75b975a27595a465a4 box12431_4_gram4_run0_eq (run_from_eq row12431Orientation.signs 32 45 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b7 box12431_4_gram4_run32_eq (run_from_eq row12431Orientation.signs 32 13 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a121303210 box12431_4_gram4_run64_eq (box12431_4_gram4_run96_eq)))

def box12431_4_gram4 : Tree 12 := .close 109 0x96535392658263728562865276a182a19271a861a26121306120321082ba21baa8b985b995b893b8b1a8539792a6a28697b586b5ba958695b3958295b9856085ba75b97597a4b6a4a59465949164a154615481a282a12130321082ba85b995b893b853b751a7509792a6a286508686957495b3958295b98593859085ba75b975b475926597a4a594b164a15461542154908395b893b8b39885b751a787b58795b6957495b9a4a15482a195b885b751a7b38787b58795b975b475427597a4a15485ba85b9b1a751a774a5b2a574958295ba75b975a27595a465a4
private theorem box12431_4_gram4_checked : box12431_4_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_4_gram4_run (by decide +kernel)

def box12431_4_gram2 : Tree 12 := .split 0 0x0 5 10 (143178775136977) box12431_4_gram3 box12431_4_gram4
private theorem box12431_4_gram2_checked : box12431_4_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_4_gram2_run box12431_4_gram2_left_eq box12431_4_gram2_right_eq box12431_4_gram3_checked box12431_4_gram4_checked

def box12431_4_gram0 : Tree 12 := .split 7 0xb197a5b461a4a564875321303210 5 10 (112960573210077) box12431_4_gram1 box12431_4_gram2
private theorem box12431_4_gram0_checked : box12431_4_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_4_start = true :=
  Tree.checkToFrom_split_eq box12431_4_gram0_run box12431_4_gram0_left_eq box12431_4_gram0_right_eq box12431_4_gram1_checked box12431_4_gram2_checked

def box12431_4 : CoherenceTree 12 := .box box12431_4_gram0

theorem box12431_4_checked : box12431_4.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12431_4_gram0)
    box12431_4_start_eq box12431_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
