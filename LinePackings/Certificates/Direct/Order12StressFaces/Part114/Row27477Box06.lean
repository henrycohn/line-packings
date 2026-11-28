module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27477_6_start : Option (Grid 12) := box27477_6_startRows.map Grid.ofRows
private theorem box27477_6_start_eq : (some (angleStart row27477Pattern row27477Cuts (206004498580110, 206373934487043))) = box27477_6_start := by decide +kernel

private def box27477_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_start.bind (run row27477Orientation.signs 6 0x321021656521216565212165))).map Grid.toRows)
private def box27477_6_gram0_run0 : Option (Grid 12) := box27477_6_gram0_run0Rows.map Grid.ofRows
private theorem box27477_6_gram0_run0_eq : (box27477_6_start.bind (run row27477Orientation.signs 6 0x321021656521216565212165)) = box27477_6_gram0_run0 := by decide +kernel

private theorem box27477_6_gram0_run : box27477_6_start.bind (run row27477Orientation.signs 6 0x321021656521216565212165) = box27477_6_gram0_run0 :=
  box27477_6_gram0_run0_eq

private def box27477_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram0_run0 0 0 1 7 (-115447380884958) false).map Grid.toRows)
private def box27477_6_gram0_left : Option (Grid 12) := box27477_6_gram0_leftRows.map Grid.ofRows
private theorem box27477_6_gram0_left_eq : splitChild? row27477Orientation.signs box27477_6_gram0_run0 0 0 1 7 (-115447380884958) false = box27477_6_gram0_left := by decide +kernel

private def box27477_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram0_run0 0 0 1 7 (-115447380884958) true).map Grid.toRows)
private def box27477_6_gram0_right : Option (Grid 12) := box27477_6_gram0_rightRows.map Grid.ofRows
private theorem box27477_6_gram0_right_eq : splitChild? row27477Orientation.signs box27477_6_gram0_run0 0 0 1 7 (-115447380884958) true = box27477_6_gram0_right := by decide +kernel

private def box27477_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621))).map Grid.toRows)
private def box27477_6_gram1_run0 : Option (Grid 12) := box27477_6_gram1_run0Rows.map Grid.ofRows
private theorem box27477_6_gram1_run0_eq : (box27477_6_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621)) = box27477_6_gram1_run0 := by decide +kernel

private theorem box27477_6_gram1_run : box27477_6_gram0_left.bind (run row27477Orientation.signs 4 0x9173735170417621) = box27477_6_gram1_run0 :=
  box27477_6_gram1_run0_eq

private def box27477_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram1_run0 0 0 0 7 (79912596700472) false).map Grid.toRows)
private def box27477_6_gram1_left : Option (Grid 12) := box27477_6_gram1_leftRows.map Grid.ofRows
private theorem box27477_6_gram1_left_eq : splitChild? row27477Orientation.signs box27477_6_gram1_run0 0 0 0 7 (79912596700472) false = box27477_6_gram1_left := by decide +kernel

private def box27477_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram1_run0 0 0 0 7 (79912596700472) true).map Grid.toRows)
private def box27477_6_gram1_right : Option (Grid 12) := box27477_6_gram1_rightRows.map Grid.ofRows
private theorem box27477_6_gram1_right_eq : splitChild? row27477Orientation.signs box27477_6_gram1_run0 0 0 0 7 (79912596700472) true = box27477_6_gram1_right := by decide +kernel

private def box27477_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram1_left.bind (run row27477Orientation.signs 2 0x50217130))).map Grid.toRows)
private def box27477_6_gram2_run0 : Option (Grid 12) := box27477_6_gram2_run0Rows.map Grid.ofRows
private theorem box27477_6_gram2_run0_eq : (box27477_6_gram1_left.bind (run row27477Orientation.signs 2 0x50217130)) = box27477_6_gram2_run0 := by decide +kernel

private theorem box27477_6_gram2_run : box27477_6_gram1_left.bind (run row27477Orientation.signs 2 0x50217130) = box27477_6_gram2_run0 :=
  box27477_6_gram2_run0_eq

private def box27477_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram2_run0 0 0 1 7 (-145854072650592) false).map Grid.toRows)
private def box27477_6_gram2_left : Option (Grid 12) := box27477_6_gram2_leftRows.map Grid.ofRows
private theorem box27477_6_gram2_left_eq : splitChild? row27477Orientation.signs box27477_6_gram2_run0 0 0 1 7 (-145854072650592) false = box27477_6_gram2_left := by decide +kernel

private def box27477_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram2_run0 0 0 1 7 (-145854072650592) true).map Grid.toRows)
private def box27477_6_gram2_right : Option (Grid 12) := box27477_6_gram2_rightRows.map Grid.ofRows
private theorem box27477_6_gram2_right_eq : splitChild? row27477Orientation.signs box27477_6_gram2_run0 0 0 1 7 (-145854072650592) true = box27477_6_gram2_right := by decide +kernel

private def box27477_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram2_left.bind (run row27477Orientation.signs 32 0x9162913296319231632191707130213032106394617497649264917390734361425196317631423170317321632143502130321061749173217376536372503254714371327176217310))).map Grid.toRows)
private def box27477_6_gram3_run0 : Option (Grid 12) := box27477_6_gram3_run0Rows.map Grid.ofRows
private theorem box27477_6_gram3_run0_eq : (box27477_6_gram2_left.bind (run row27477Orientation.signs 32 0x9162913296319231632191707130213032106394617497649264917390734361425196317631423170317321632143502130321061749173217376536372503254714371327176217310)) = box27477_6_gram3_run0 := by decide +kernel

private def box27477_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram3_run0.bind (run row27477Orientation.signs 5 0x91629132963192316321))).map Grid.toRows)
private def box27477_6_gram3_run32 : Option (Grid 12) := box27477_6_gram3_run32Rows.map Grid.ofRows
private theorem box27477_6_gram3_run32_eq : (box27477_6_gram3_run0.bind (run row27477Orientation.signs 5 0x91629132963192316321)) = box27477_6_gram3_run32 := by decide +kernel

private theorem box27477_6_gram3_run : box27477_6_gram2_left.bind (run row27477Orientation.signs 37 0x9162913296319231632191707130213032106394617497649264917390734361425196317631423170317321632143502130321061749173217376536372503254714371327176217310) = box27477_6_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 5 0x9162913296319231632191707130213032106394617497649264917390734361425196317631423170317321632143502130321061749173217376536372503254714371327176217310 box27477_6_gram3_run0_eq (box27477_6_gram3_run32_eq)

def box27477_6_gram3 : Tree 12 := .close 37 0x9162913296319231632191707130213032106394617497649264917390734361425196317631423170317321632143502130321061749173217376536372503254714371327176217310
private theorem box27477_6_gram3_checked : box27477_6_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram3_run (by decide +kernel)

private def box27477_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram2_right.bind (run row27477Orientation.signs 4 0x9540954154717651))).map Grid.toRows)
private def box27477_6_gram4_run0 : Option (Grid 12) := box27477_6_gram4_run0Rows.map Grid.ofRows
private theorem box27477_6_gram4_run0_eq : (box27477_6_gram2_right.bind (run row27477Orientation.signs 4 0x9540954154717651)) = box27477_6_gram4_run0 := by decide +kernel

private theorem box27477_6_gram4_run : box27477_6_gram2_right.bind (run row27477Orientation.signs 4 0x9540954154717651) = box27477_6_gram4_run0 :=
  box27477_6_gram4_run0_eq

private def box27477_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram4_run0 0 0 0 7 (49988352393225) false).map Grid.toRows)
private def box27477_6_gram4_left : Option (Grid 12) := box27477_6_gram4_leftRows.map Grid.ofRows
private theorem box27477_6_gram4_left_eq : splitChild? row27477Orientation.signs box27477_6_gram4_run0 0 0 0 7 (49988352393225) false = box27477_6_gram4_left := by decide +kernel

private def box27477_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram4_run0 0 0 0 7 (49988352393225) true).map Grid.toRows)
private def box27477_6_gram4_right : Option (Grid 12) := box27477_6_gram4_rightRows.map Grid.ofRows
private theorem box27477_6_gram4_right_eq : splitChild? row27477Orientation.signs box27477_6_gram4_run0 0 0 0 7 (49988352393225) true = box27477_6_gram4_right := by decide +kernel

private def box27477_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram4_left.bind (run row27477Orientation.signs 32 0x9163619296726372916291329670321063976094617497649264769392739073965342714251762163215321547073509740213032106395917563949573907350739653925365216321532160215021967095702130732063203210602150214350213095734370927032709740))).map Grid.toRows)
private def box27477_6_gram5_run0 : Option (Grid 12) := box27477_6_gram5_run0Rows.map Grid.ofRows
private theorem box27477_6_gram5_run0_eq : (box27477_6_gram4_left.bind (run row27477Orientation.signs 32 0x9163619296726372916291329670321063976094617497649264769392739073965342714251762163215321547073509740213032106395917563949573907350739653925365216321532160215021967095702130732063203210602150214350213095734370927032709740)) = box27477_6_gram5_run0 := by decide +kernel

private def box27477_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram5_run0.bind (run row27477Orientation.signs 23 0x91636192967263729162913296703210639760946174976492647693927390739653427142517621632153215470))).map Grid.toRows)
private def box27477_6_gram5_run32 : Option (Grid 12) := box27477_6_gram5_run32Rows.map Grid.ofRows
private theorem box27477_6_gram5_run32_eq : (box27477_6_gram5_run0.bind (run row27477Orientation.signs 23 0x91636192967263729162913296703210639760946174976492647693927390739653427142517621632153215470)) = box27477_6_gram5_run32 := by decide +kernel

private theorem box27477_6_gram5_run : box27477_6_gram4_left.bind (run row27477Orientation.signs 55 0x9163619296726372916291329670321063976094617497649264769392739073965342714251762163215321547073509740213032106395917563949573907350739653925365216321532160215021967095702130732063203210602150214350213095734370927032709740) = box27477_6_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 23 0x9163619296726372916291329670321063976094617497649264769392739073965342714251762163215321547073509740213032106395917563949573907350739653925365216321532160215021967095702130732063203210602150214350213095734370927032709740 box27477_6_gram5_run0_eq (box27477_6_gram5_run32_eq)

def box27477_6_gram5 : Tree 12 := .close 55 0x9163619296726372916291329670321063976094617497649264769392739073965342714251762163215321547073509740213032106395917563949573907350739653925365216321532160215021967095702130732063203210602150214350213095734370927032709740
private theorem box27477_6_gram5_checked : box27477_6_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram5_run (by decide +kernel)

private def box27477_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram4_right.bind (run row27477Orientation.signs 12 0x502196702130762032106094967021309573607232707310))).map Grid.toRows)
private def box27477_6_gram6_run0 : Option (Grid 12) := box27477_6_gram6_run0Rows.map Grid.ofRows
private theorem box27477_6_gram6_run0_eq : (box27477_6_gram4_right.bind (run row27477Orientation.signs 12 0x502196702130762032106094967021309573607232707310)) = box27477_6_gram6_run0 := by decide +kernel

private theorem box27477_6_gram6_run : box27477_6_gram4_right.bind (run row27477Orientation.signs 12 0x502196702130762032106094967021309573607232707310) = box27477_6_gram6_run0 :=
  box27477_6_gram6_run0_eq

private def box27477_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram6_run0 0 0 1 7 (-130650726767775) false).map Grid.toRows)
private def box27477_6_gram6_left : Option (Grid 12) := box27477_6_gram6_leftRows.map Grid.ofRows
private theorem box27477_6_gram6_left_eq : splitChild? row27477Orientation.signs box27477_6_gram6_run0 0 0 1 7 (-130650726767775) false = box27477_6_gram6_left := by decide +kernel

private def box27477_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram6_run0 0 0 1 7 (-130650726767775) true).map Grid.toRows)
private def box27477_6_gram6_right : Option (Grid 12) := box27477_6_gram6_rightRows.map Grid.ofRows
private theorem box27477_6_gram6_right_eq : splitChild? row27477Orientation.signs box27477_6_gram6_run0 0 0 1 7 (-130650726767775) true = box27477_6_gram6_right := by decide +kernel

private def box27477_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram6_left.bind (run row27477Orientation.signs 20 0x70969073607276909670762060949764907340514031967043509764507360725471437176217310))).map Grid.toRows)
private def box27477_6_gram7_run0 : Option (Grid 12) := box27477_6_gram7_run0Rows.map Grid.ofRows
private theorem box27477_6_gram7_run0_eq : (box27477_6_gram6_left.bind (run row27477Orientation.signs 20 0x70969073607276909670762060949764907340514031967043509764507360725471437176217310)) = box27477_6_gram7_run0 := by decide +kernel

private theorem box27477_6_gram7_run : box27477_6_gram6_left.bind (run row27477Orientation.signs 20 0x70969073607276909670762060949764907340514031967043509764507360725471437176217310) = box27477_6_gram7_run0 :=
  box27477_6_gram7_run0_eq

def box27477_6_gram7 : Tree 12 := .close 20 0x70969073607276909670762060949764907340514031967043509764507360725471437176217310
private theorem box27477_6_gram7_checked : box27477_6_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram7_run (by decide +kernel)

private def box27477_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram6_right.bind (run row27477Orientation.signs 8 0x92535341435050616094926442655471))).map Grid.toRows)
private def box27477_6_gram8_run0 : Option (Grid 12) := box27477_6_gram8_run0Rows.map Grid.ofRows
private theorem box27477_6_gram8_run0_eq : (box27477_6_gram6_right.bind (run row27477Orientation.signs 8 0x92535341435050616094926442655471)) = box27477_6_gram8_run0 := by decide +kernel

private theorem box27477_6_gram8_run : box27477_6_gram6_right.bind (run row27477Orientation.signs 8 0x92535341435050616094926442655471) = box27477_6_gram8_run0 :=
  box27477_6_gram8_run0_eq

private def box27477_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram8_run0 0 0 0 7 (64950474546848) false).map Grid.toRows)
private def box27477_6_gram8_left : Option (Grid 12) := box27477_6_gram8_leftRows.map Grid.ofRows
private theorem box27477_6_gram8_left_eq : splitChild? row27477Orientation.signs box27477_6_gram8_run0 0 0 0 7 (64950474546848) false = box27477_6_gram8_left := by decide +kernel

private def box27477_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram8_run0 0 0 0 7 (64950474546848) true).map Grid.toRows)
private def box27477_6_gram8_right : Option (Grid 12) := box27477_6_gram8_rightRows.map Grid.ofRows
private theorem box27477_6_gram8_right_eq : splitChild? row27477Orientation.signs box27477_6_gram8_run0 0 0 0 7 (64950474546848) true = box27477_6_gram8_right := by decide +kernel

private def box27477_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926442519670927042702170213032109764427160219670764021307620609497644071967032707310))).map Grid.toRows)
private def box27477_6_gram9_run0 : Option (Grid 12) := box27477_6_gram9_run0Rows.map Grid.ofRows
private theorem box27477_6_gram9_run0_eq : (box27477_6_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926442519670927042702170213032109764427160219670764021307620609497644071967032707310)) = box27477_6_gram9_run0 := by decide +kernel

private theorem box27477_6_gram9_run : box27477_6_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926442519670927042702170213032109764427160219670764021307620609497644071967032707310) = box27477_6_gram9_run0 :=
  box27477_6_gram9_run0_eq

def box27477_6_gram9 : Tree 12 := .close 27 0x907373929072321032979764926442519670927042702170213032109764427160219670764021307620609497644071967032707310
private theorem box27477_6_gram9_checked : box27477_6_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram9_run (by decide +kernel)

private def box27477_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27477_6_gram10_run0 : Option (Grid 12) := box27477_6_gram10_run0Rows.map Grid.ofRows
private theorem box27477_6_gram10_run0_eq : (box27477_6_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620)) = box27477_6_gram10_run0 := by decide +kernel

private theorem box27477_6_gram10_run : box27477_6_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620) = box27477_6_gram10_run0 :=
  box27477_6_gram10_run0_eq

def box27477_6_gram10 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27477_6_gram10_checked : box27477_6_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram10_run (by decide +kernel)

def box27477_6_gram8 : Tree 12 := .split 8 0x92535341435050616094926442655471 0 7 (64950474546848) box27477_6_gram9 box27477_6_gram10
private theorem box27477_6_gram8_checked : box27477_6_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_6_gram8_run box27477_6_gram8_left_eq box27477_6_gram8_right_eq box27477_6_gram9_checked box27477_6_gram10_checked

def box27477_6_gram6 : Tree 12 := .split 12 0x502196702130762032106094967021309573607232707310 1 7 (-130650726767775) box27477_6_gram7 box27477_6_gram8
private theorem box27477_6_gram6_checked : box27477_6_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_6_gram6_run box27477_6_gram6_left_eq box27477_6_gram6_right_eq box27477_6_gram7_checked box27477_6_gram8_checked

def box27477_6_gram4 : Tree 12 := .split 4 0x9540954154717651 0 7 (49988352393225) box27477_6_gram5 box27477_6_gram6
private theorem box27477_6_gram4_checked : box27477_6_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_6_gram4_run box27477_6_gram4_left_eq box27477_6_gram4_right_eq box27477_6_gram5_checked box27477_6_gram6_checked

def box27477_6_gram2 : Tree 12 := .split 2 0x50217130 1 7 (-145854072650592) box27477_6_gram3 box27477_6_gram4
private theorem box27477_6_gram2_checked : box27477_6_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_6_gram2_run box27477_6_gram2_left_eq box27477_6_gram2_right_eq box27477_6_gram3_checked box27477_6_gram4_checked

private def box27477_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954095736072547150719541547071307310))).map Grid.toRows)
private def box27477_6_gram11_run0 : Option (Grid 12) := box27477_6_gram11_run0Rows.map Grid.ofRows
private theorem box27477_6_gram11_run0_eq : (box27477_6_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954095736072547150719541547071307310)) = box27477_6_gram11_run0 := by decide +kernel

private theorem box27477_6_gram11_run : box27477_6_gram1_right.bind (run row27477Orientation.signs 13 0x9064607276909650954095736072547150719541547071307310) = box27477_6_gram11_run0 :=
  box27477_6_gram11_run0_eq

def box27477_6_gram11 : Tree 12 := .close 13 0x9064607276909650954095736072547150719541547071307310
private theorem box27477_6_gram11_checked : box27477_6_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram11_run (by decide +kernel)

def box27477_6_gram1 : Tree 12 := .split 4 0x9173735170417621 0 7 (79912596700472) box27477_6_gram2 box27477_6_gram11
private theorem box27477_6_gram1_checked : box27477_6_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_6_gram1_run box27477_6_gram1_left_eq box27477_6_gram1_right_eq box27477_6_gram2_checked box27477_6_gram11_checked

private def box27477_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_6_gram12_run0 : Option (Grid 12) := box27477_6_gram12_run0Rows.map Grid.ofRows
private theorem box27477_6_gram12_run0_eq : (box27477_6_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_6_gram12_run0 := by decide +kernel

private theorem box27477_6_gram12_run : box27477_6_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_6_gram12_run0 :=
  box27477_6_gram12_run0_eq

private def box27477_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram12_run0 0 0 0 7 (85002520405980) false).map Grid.toRows)
private def box27477_6_gram12_left : Option (Grid 12) := box27477_6_gram12_leftRows.map Grid.ofRows
private theorem box27477_6_gram12_left_eq : splitChild? row27477Orientation.signs box27477_6_gram12_run0 0 0 0 7 (85002520405980) false = box27477_6_gram12_left := by decide +kernel

private def box27477_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram12_run0 0 0 0 7 (85002520405980) true).map Grid.toRows)
private def box27477_6_gram12_right : Option (Grid 12) := box27477_6_gram12_rightRows.map Grid.ofRows
private theorem box27477_6_gram12_right_eq : splitChild? row27477Orientation.signs box27477_6_gram12_run0 0 0 0 7 (85002520405980) true = box27477_6_gram12_right := by decide +kernel

private theorem box27477_6_gram13_run : box27477_6_gram12_left.bind (run row27477Orientation.signs 0 0x0) = box27477_6_gram12_left :=
  run_from_zero row27477Orientation.signs 0 box27477_6_gram12_left

private def box27477_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram12_left 0 0 1 7 (-69984104083916) false).map Grid.toRows)
private def box27477_6_gram13_left : Option (Grid 12) := box27477_6_gram13_leftRows.map Grid.ofRows
private theorem box27477_6_gram13_left_eq : splitChild? row27477Orientation.signs box27477_6_gram12_left 0 0 1 7 (-69984104083916) false = box27477_6_gram13_left := by decide +kernel

private def box27477_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram12_left 0 0 1 7 (-69984104083916) true).map Grid.toRows)
private def box27477_6_gram13_right : Option (Grid 12) := box27477_6_gram13_rightRows.map Grid.ofRows
private theorem box27477_6_gram13_right_eq : splitChild? row27477Orientation.signs box27477_6_gram12_left 0 0 1 7 (-69984104083916) true = box27477_6_gram13_right := by decide +kernel

private theorem box27477_6_gram14_run : box27477_6_gram13_left.bind (run row27477Orientation.signs 0 0x0) = box27477_6_gram13_left :=
  run_from_zero row27477Orientation.signs 0 box27477_6_gram13_left

private def box27477_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram13_left 0 0 0 7 (52533314245979) false).map Grid.toRows)
private def box27477_6_gram14_left : Option (Grid 12) := box27477_6_gram14_leftRows.map Grid.ofRows
private theorem box27477_6_gram14_left_eq : splitChild? row27477Orientation.signs box27477_6_gram13_left 0 0 0 7 (52533314245979) false = box27477_6_gram14_left := by decide +kernel

private def box27477_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram13_left 0 0 0 7 (52533314245979) true).map Grid.toRows)
private def box27477_6_gram14_right : Option (Grid 12) := box27477_6_gram14_rightRows.map Grid.ofRows
private theorem box27477_6_gram14_right_eq : splitChild? row27477Orientation.signs box27477_6_gram13_left 0 0 0 7 (52533314245979) true = box27477_6_gram14_right := by decide +kernel

private def box27477_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram14_left.bind (run row27477Orientation.signs 9 0x703173217130213073203210213032707310))).map Grid.toRows)
private def box27477_6_gram15_run0 : Option (Grid 12) := box27477_6_gram15_run0Rows.map Grid.ofRows
private theorem box27477_6_gram15_run0_eq : (box27477_6_gram14_left.bind (run row27477Orientation.signs 9 0x703173217130213073203210213032707310)) = box27477_6_gram15_run0 := by decide +kernel

private theorem box27477_6_gram15_run : box27477_6_gram14_left.bind (run row27477Orientation.signs 9 0x703173217130213073203210213032707310) = box27477_6_gram15_run0 :=
  box27477_6_gram15_run0_eq

def box27477_6_gram15 : Tree 12 := .close 9 0x703173217130213073203210213032707310
private theorem box27477_6_gram15_checked : box27477_6_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram15_run (by decide +kernel)

private def box27477_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram14_right.bind (run row27477Orientation.signs 11 0x96706174213076206072764060949670607232707640))).map Grid.toRows)
private def box27477_6_gram16_run0 : Option (Grid 12) := box27477_6_gram16_run0Rows.map Grid.ofRows
private theorem box27477_6_gram16_run0_eq : (box27477_6_gram14_right.bind (run row27477Orientation.signs 11 0x96706174213076206072764060949670607232707640)) = box27477_6_gram16_run0 := by decide +kernel

private theorem box27477_6_gram16_run : box27477_6_gram14_right.bind (run row27477Orientation.signs 11 0x96706174213076206072764060949670607232707640) = box27477_6_gram16_run0 :=
  box27477_6_gram16_run0_eq

private def box27477_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram16_run0 0 0 1 7 (-92715742484437) false).map Grid.toRows)
private def box27477_6_gram16_left : Option (Grid 12) := box27477_6_gram16_leftRows.map Grid.ofRows
private theorem box27477_6_gram16_left_eq : splitChild? row27477Orientation.signs box27477_6_gram16_run0 0 0 1 7 (-92715742484437) false = box27477_6_gram16_left := by decide +kernel

private def box27477_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram16_run0 0 0 1 7 (-92715742484437) true).map Grid.toRows)
private def box27477_6_gram16_right : Option (Grid 12) := box27477_6_gram16_rightRows.map Grid.ofRows
private theorem box27477_6_gram16_right_eq : splitChild? row27477Orientation.signs box27477_6_gram16_run0 0 0 1 7 (-92715742484437) true = box27477_6_gram16_right := by decide +kernel

private def box27477_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram16_left.bind (run row27477Orientation.signs 3 0x652142655471))).map Grid.toRows)
private def box27477_6_gram17_run0 : Option (Grid 12) := box27477_6_gram17_run0Rows.map Grid.ofRows
private theorem box27477_6_gram17_run0_eq : (box27477_6_gram16_left.bind (run row27477Orientation.signs 3 0x652142655471)) = box27477_6_gram17_run0 := by decide +kernel

private theorem box27477_6_gram17_run : box27477_6_gram16_left.bind (run row27477Orientation.signs 3 0x652142655471) = box27477_6_gram17_run0 :=
  box27477_6_gram17_run0_eq

private def box27477_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram17_run0 0 0 0 7 (68767917325979) false).map Grid.toRows)
private def box27477_6_gram17_left : Option (Grid 12) := box27477_6_gram17_leftRows.map Grid.ofRows
private theorem box27477_6_gram17_left_eq : splitChild? row27477Orientation.signs box27477_6_gram17_run0 0 0 0 7 (68767917325979) false = box27477_6_gram17_left := by decide +kernel

private def box27477_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_6_gram17_run0 0 0 0 7 (68767917325979) true).map Grid.toRows)
private def box27477_6_gram17_right : Option (Grid 12) := box27477_6_gram17_rightRows.map Grid.ofRows
private theorem box27477_6_gram17_right_eq : splitChild? row27477Orientation.signs box27477_6_gram17_run0 0 0 0 7 (68767917325979) true = box27477_6_gram17_right := by decide +kernel

private def box27477_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram17_left.bind (run row27477Orientation.signs 32 0x913232619231913021306120321063959175609492649064953252714271405195416521602192702130632053103210917661749764926450715021967042707640213076206120321021656094617450744071327076207310))).map Grid.toRows)
private def box27477_6_gram18_run0 : Option (Grid 12) := box27477_6_gram18_run0Rows.map Grid.ofRows
private theorem box27477_6_gram18_run0_eq : (box27477_6_gram17_left.bind (run row27477Orientation.signs 32 0x913232619231913021306120321063959175609492649064953252714271405195416521602192702130632053103210917661749764926450715021967042707640213076206120321021656094617450744071327076207310)) = box27477_6_gram18_run0 := by decide +kernel

private def box27477_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram18_run0.bind (run row27477Orientation.signs 13 0x9132326192319130213061203210639591756094926490649532))).map Grid.toRows)
private def box27477_6_gram18_run32 : Option (Grid 12) := box27477_6_gram18_run32Rows.map Grid.ofRows
private theorem box27477_6_gram18_run32_eq : (box27477_6_gram18_run0.bind (run row27477Orientation.signs 13 0x9132326192319130213061203210639591756094926490649532)) = box27477_6_gram18_run32 := by decide +kernel

private theorem box27477_6_gram18_run : box27477_6_gram17_left.bind (run row27477Orientation.signs 45 0x913232619231913021306120321063959175609492649064953252714271405195416521602192702130632053103210917661749764926450715021967042707640213076206120321021656094617450744071327076207310) = box27477_6_gram18_run32 :=
  run_from_eq row27477Orientation.signs 32 13 0x913232619231913021306120321063959175609492649064953252714271405195416521602192702130632053103210917661749764926450715021967042707640213076206120321021656094617450744071327076207310 box27477_6_gram18_run0_eq (box27477_6_gram18_run32_eq)

def box27477_6_gram18 : Tree 12 := .close 45 0x913232619231913021306120321063959175609492649064953252714271405195416521602192702130632053103210917661749764926450715021967042707640213076206120321021656094617450744071327076207310
private theorem box27477_6_gram18_checked : box27477_6_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27477_6_gram18_run (by decide +kernel)

private def box27477_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram17_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27477_6_gram19_run0 : Option (Grid 12) := box27477_6_gram19_run0Rows.map Grid.ofRows
private theorem box27477_6_gram19_run0_eq : (box27477_6_gram17_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620)) = box27477_6_gram19_run0 := by decide +kernel

private theorem box27477_6_gram19_run : box27477_6_gram17_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620) = box27477_6_gram19_run0 :=
  box27477_6_gram19_run0_eq

def box27477_6_gram19 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27477_6_gram19_checked : box27477_6_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram19_run (by decide +kernel)

def box27477_6_gram17 : Tree 12 := .split 3 0x652142655471 0 7 (68767917325979) box27477_6_gram18 box27477_6_gram19
private theorem box27477_6_gram17_checked : box27477_6_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27477_6_gram17_run box27477_6_gram17_left_eq box27477_6_gram17_right_eq box27477_6_gram18_checked box27477_6_gram19_checked

private def box27477_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram16_right.bind (run row27477Orientation.signs 19 0x6120609461744051762150212130321050715461506121306094617454714071765132707310))).map Grid.toRows)
private def box27477_6_gram20_run0 : Option (Grid 12) := box27477_6_gram20_run0Rows.map Grid.ofRows
private theorem box27477_6_gram20_run0_eq : (box27477_6_gram16_right.bind (run row27477Orientation.signs 19 0x6120609461744051762150212130321050715461506121306094617454714071765132707310)) = box27477_6_gram20_run0 := by decide +kernel

private theorem box27477_6_gram20_run : box27477_6_gram16_right.bind (run row27477Orientation.signs 19 0x6120609461744051762150212130321050715461506121306094617454714071765132707310) = box27477_6_gram20_run0 :=
  box27477_6_gram20_run0_eq

def box27477_6_gram20 : Tree 12 := .close 19 0x6120609461744051762150212130321050715461506121306094617454714071765132707310
private theorem box27477_6_gram20_checked : box27477_6_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram20_run (by decide +kernel)

def box27477_6_gram16 : Tree 12 := .split 11 0x96706174213076206072764060949670607232707640 1 7 (-92715742484437) box27477_6_gram17 box27477_6_gram20
private theorem box27477_6_gram16_checked : box27477_6_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27477_6_gram16_run box27477_6_gram16_left_eq box27477_6_gram16_right_eq box27477_6_gram17_checked box27477_6_gram20_checked

def box27477_6_gram14 : Tree 12 := .split 0 0x0 0 7 (52533314245979) box27477_6_gram15 box27477_6_gram16
private theorem box27477_6_gram14_checked : box27477_6_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_6_gram14_run box27477_6_gram14_left_eq box27477_6_gram14_right_eq box27477_6_gram15_checked box27477_6_gram16_checked

private def box27477_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram13_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_6_gram21_run0 : Option (Grid 12) := box27477_6_gram21_run0Rows.map Grid.ofRows
private theorem box27477_6_gram21_run0_eq : (box27477_6_gram13_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_6_gram21_run0 := by decide +kernel

private theorem box27477_6_gram21_run : box27477_6_gram13_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_6_gram21_run0 :=
  box27477_6_gram21_run0_eq

def box27477_6_gram21 : Tree 12 := .close 2 0x60545471
private theorem box27477_6_gram21_checked : box27477_6_gram21.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram21_run (by decide +kernel)

def box27477_6_gram13 : Tree 12 := .split 0 0x0 1 7 (-69984104083916) box27477_6_gram14 box27477_6_gram21
private theorem box27477_6_gram13_checked : box27477_6_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_6_gram13_run box27477_6_gram13_left_eq box27477_6_gram13_right_eq box27477_6_gram14_checked box27477_6_gram21_checked

private def box27477_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_6_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_6_gram22_run0 : Option (Grid 12) := box27477_6_gram22_run0Rows.map Grid.ofRows
private theorem box27477_6_gram22_run0_eq : (box27477_6_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_6_gram22_run0 := by decide +kernel

private theorem box27477_6_gram22_run : box27477_6_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_6_gram22_run0 :=
  box27477_6_gram22_run0_eq

def box27477_6_gram22 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_6_gram22_checked : box27477_6_gram22.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_6_gram22_run (by decide +kernel)

def box27477_6_gram12 : Tree 12 := .split 3 0x609496717651 0 7 (85002520405980) box27477_6_gram13 box27477_6_gram22
private theorem box27477_6_gram12_checked : box27477_6_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_6_gram12_run box27477_6_gram12_left_eq box27477_6_gram12_right_eq box27477_6_gram13_checked box27477_6_gram22_checked

def box27477_6_gram0 : Tree 12 := .split 6 0x321021656521216565212165 1 7 (-115447380884958) box27477_6_gram1 box27477_6_gram12
private theorem box27477_6_gram0_checked : box27477_6_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_6_start = true :=
  Tree.checkToFrom_split_eq box27477_6_gram0_run box27477_6_gram0_left_eq box27477_6_gram0_right_eq box27477_6_gram1_checked box27477_6_gram12_checked

def box27477_6 : CoherenceTree 12 := .box box27477_6_gram0

theorem box27477_6_checked : box27477_6.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27477_6_gram0)
    box27477_6_start_eq box27477_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
