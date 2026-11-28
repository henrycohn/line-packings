module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_1_gram56_run : box27658_1_gram48_right.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram48_right :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram48_right

private def box27658_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram48_right 0 0 1 7 (-81775185513550) false).map Grid.toRows)
private def box27658_1_gram56_left : Option (Grid 12) := box27658_1_gram56_leftRows.map Grid.ofRows
private theorem box27658_1_gram56_left_eq : splitChild? row27658Orientation.signs box27658_1_gram48_right 0 0 1 7 (-81775185513550) false = box27658_1_gram56_left := by decide +kernel

private def box27658_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram48_right 0 0 1 7 (-81775185513550) true).map Grid.toRows)
private def box27658_1_gram56_right : Option (Grid 12) := box27658_1_gram56_rightRows.map Grid.ofRows
private theorem box27658_1_gram56_right_eq : splitChild? row27658Orientation.signs box27658_1_gram48_right 0 0 1 7 (-81775185513550) true = box27658_1_gram56_right := by decide +kernel

private def box27658_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram56_left.bind (run row27658Orientation.signs 4 0x9753954050717310))).map Grid.toRows)
private def box27658_1_gram57_run0 : Option (Grid 12) := box27658_1_gram57_run0Rows.map Grid.ofRows
private theorem box27658_1_gram57_run0_eq : (box27658_1_gram56_left.bind (run row27658Orientation.signs 4 0x9753954050717310)) = box27658_1_gram57_run0 := by decide +kernel

private theorem box27658_1_gram57_run : box27658_1_gram56_left.bind (run row27658Orientation.signs 4 0x9753954050717310) = box27658_1_gram57_run0 :=
  box27658_1_gram57_run0_eq

private def box27658_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram57_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27658_1_gram57_left : Option (Grid 12) := box27658_1_gram57_leftRows.map Grid.ofRows
private theorem box27658_1_gram57_left_eq : splitChild? row27658Orientation.signs box27658_1_gram57_run0 0 0 0 7 (97738368295837) false = box27658_1_gram57_left := by decide +kernel

private def box27658_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram57_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27658_1_gram57_right : Option (Grid 12) := box27658_1_gram57_rightRows.map Grid.ofRows
private theorem box27658_1_gram57_right_eq : splitChild? row27658Orientation.signs box27658_1_gram57_run0 0 0 0 7 (97738368295837) true = box27658_1_gram57_right := by decide +kernel

private def box27658_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram57_left.bind (run row27658Orientation.signs 7 0x7692927097402130407132707310))).map Grid.toRows)
private def box27658_1_gram58_run0 : Option (Grid 12) := box27658_1_gram58_run0Rows.map Grid.ofRows
private theorem box27658_1_gram58_run0_eq : (box27658_1_gram57_left.bind (run row27658Orientation.signs 7 0x7692927097402130407132707310)) = box27658_1_gram58_run0 := by decide +kernel

private theorem box27658_1_gram58_run : box27658_1_gram57_left.bind (run row27658Orientation.signs 7 0x7692927097402130407132707310) = box27658_1_gram58_run0 :=
  box27658_1_gram58_run0_eq

private def box27658_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram58_run0 0 0 1 7 (-92957594060868) false).map Grid.toRows)
private def box27658_1_gram58_left : Option (Grid 12) := box27658_1_gram58_leftRows.map Grid.ofRows
private theorem box27658_1_gram58_left_eq : splitChild? row27658Orientation.signs box27658_1_gram58_run0 0 0 1 7 (-92957594060868) false = box27658_1_gram58_left := by decide +kernel

private def box27658_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram58_run0 0 0 1 7 (-92957594060868) true).map Grid.toRows)
private def box27658_1_gram58_right : Option (Grid 12) := box27658_1_gram58_rightRows.map Grid.ofRows
private theorem box27658_1_gram58_right_eq : splitChild? row27658Orientation.signs box27658_1_gram58_run0 0 0 1 7 (-92957594060868) true = box27658_1_gram58_right := by decide +kernel

private def box27658_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram58_left.bind (run row27658Orientation.signs 7 0x2130612060737632547132707310))).map Grid.toRows)
private def box27658_1_gram59_run0 : Option (Grid 12) := box27658_1_gram59_run0Rows.map Grid.ofRows
private theorem box27658_1_gram59_run0_eq : (box27658_1_gram58_left.bind (run row27658Orientation.signs 7 0x2130612060737632547132707310)) = box27658_1_gram59_run0 := by decide +kernel

private theorem box27658_1_gram59_run : box27658_1_gram58_left.bind (run row27658Orientation.signs 7 0x2130612060737632547132707310) = box27658_1_gram59_run0 :=
  box27658_1_gram59_run0_eq

private def box27658_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram59_run0 0 0 0 7 (91805680148251) false).map Grid.toRows)
private def box27658_1_gram59_left : Option (Grid 12) := box27658_1_gram59_leftRows.map Grid.ofRows
private theorem box27658_1_gram59_left_eq : splitChild? row27658Orientation.signs box27658_1_gram59_run0 0 0 0 7 (91805680148251) false = box27658_1_gram59_left := by decide +kernel

private def box27658_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram59_run0 0 0 0 7 (91805680148251) true).map Grid.toRows)
private def box27658_1_gram59_right : Option (Grid 12) := box27658_1_gram59_rightRows.map Grid.ofRows
private theorem box27658_1_gram59_right_eq : splitChild? row27658Orientation.signs box27658_1_gram59_run0 0 0 0 7 (91805680148251) true = box27658_1_gram59_right := by decide +kernel

private def box27658_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram59_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab296b6a5b284b18492536532b28142515321b690b29084708270b170b5409540b084b08380736073807261328271527150714071327021707310))).map Grid.toRows)
private def box27658_1_gram60_run0 : Option (Grid 12) := box27658_1_gram60_run0Rows.map Grid.ofRows
private theorem box27658_1_gram60_run0_eq : (box27658_1_gram59_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab296b6a5b284b18492536532b28142515321b690b29084708270b170b5409540b084b08380736073807261328271527150714071327021707310)) = box27658_1_gram60_run0 := by decide +kernel

private def box27658_1_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram60_run0.bind (run row27658Orientation.signs 1 0xb162))).map Grid.toRows)
private def box27658_1_gram60_run32 : Option (Grid 12) := box27658_1_gram60_run32Rows.map Grid.ofRows
private theorem box27658_1_gram60_run32_eq : (box27658_1_gram60_run0.bind (run row27658Orientation.signs 1 0xb162)) = box27658_1_gram60_run32 := by decide +kernel

private theorem box27658_1_gram60_run : box27658_1_gram59_left.bind (run row27658Orientation.signs 33 0xb162b152615265bab296b6a5b284b18492536532b28142515321b690b29084708270b170b5409540b084b08380736073807261328271527150714071327021707310) = box27658_1_gram60_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xb162b152615265bab296b6a5b284b18492536532b28142515321b690b29084708270b170b5409540b084b08380736073807261328271527150714071327021707310 box27658_1_gram60_run0_eq (box27658_1_gram60_run32_eq)

def box27658_1_gram60 : Tree 12 := .close 33 0xb162b152615265bab296b6a5b284b18492536532b28142515321b690b29084708270b170b5409540b084b08380736073807261328271527150714071327021707310
private theorem box27658_1_gram60_checked : box27658_1_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram60_run (by decide +kernel)

private def box27658_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram59_right.bind (run row27658Orientation.signs 32 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a296917490539270a9509740954090539152b5409540b0849053405195409053a05250715341b2909540b084b083807350734371827152718071507140715341437021707310))).map Grid.toRows)
private def box27658_1_gram61_run0 : Option (Grid 12) := box27658_1_gram61_run0Rows.map Grid.ofRows
private theorem box27658_1_gram61_run0_eq : (box27658_1_gram59_right.bind (run row27658Orientation.signs 32 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a296917490539270a9509740954090539152b5409540b0849053405195409053a05250715341b2909540b084b083807350734371827152718071507140715341437021707310)) = box27658_1_gram61_run0 := by decide +kernel

private def box27658_1_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram61_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a29691749053))).map Grid.toRows)
private def box27658_1_gram61_run32 : Option (Grid 12) := box27658_1_gram61_run32Rows.map Grid.ofRows
private theorem box27658_1_gram61_run32_eq : (box27658_1_gram61_run0.bind (run row27658Orientation.signs 32 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a29691749053)) = box27658_1_gram61_run32 := by decide +kernel

private def box27658_1_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram61_run32.bind (run row27658Orientation.signs 2 0xb182b152))).map Grid.toRows)
private def box27658_1_gram61_run64 : Option (Grid 12) := box27658_1_gram61_run64Rows.map Grid.ofRows
private theorem box27658_1_gram61_run64_eq : (box27658_1_gram61_run32.bind (run row27658Orientation.signs 2 0xb182b152)) = box27658_1_gram61_run64 := by decide +kernel

private theorem box27658_1_gram61_run : box27658_1_gram59_right.bind (run row27658Orientation.signs 66 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a296917490539270a9509740954090539152b5409540b0849053405195409053a05250715341b2909540b084b083807350734371827152718071507140715341437021707310) = box27658_1_gram61_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a296917490539270a9509740954090539152b5409540b0849053405195409053a05250715341b2909540b084b083807350734371827152718071507140715341437021707310 box27658_1_gram61_run0_eq (run_from_eq row27658Orientation.signs 32 2 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a29691749053 box27658_1_gram61_run32_eq (box27658_1_gram61_run64_eq))

def box27658_1_gram61 : Tree 12 := .close 66 0xb182b15282b1b2a1b281a296b2a5b184b1939173b352b152a152a950a296b2a5a052a950a296a0529270a950a296a052a9509740a296a0529270a9509540a296917490539270a9509740954090539152b5409540b0849053405195409053a05250715341b2909540b084b083807350734371827152718071507140715341437021707310
private theorem box27658_1_gram61_checked : box27658_1_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram61_run (by decide +kernel)

def box27658_1_gram59 : Tree 12 := .split 7 0x2130612060737632547132707310 0 7 (91805680148251) box27658_1_gram60 box27658_1_gram61
private theorem box27658_1_gram59_checked : box27658_1_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram59_run box27658_1_gram59_left_eq box27658_1_gram59_right_eq box27658_1_gram60_checked box27658_1_gram61_checked

private def box27658_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram58_right.bind (run row27658Orientation.signs 32 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296b284b18492536132b28150715321b690b29092708270b170974095406120b0845074b08380736073807276325471827152714271507140714251327021707310))).map Grid.toRows)
private def box27658_1_gram62_run0 : Option (Grid 12) := box27658_1_gram62_run0Rows.map Grid.ofRows
private theorem box27658_1_gram62_run0_eq : (box27658_1_gram58_right.bind (run row27658Orientation.signs 32 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296b284b18492536132b28150715321b690b29092708270b170974095406120b0845074b08380736073807276325471827152714271507140714251327021707310)) = box27658_1_gram62_run0 := by decide +kernel

private def box27658_1_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram62_run0.bind (run row27658Orientation.signs 15 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296))).map Grid.toRows)
private def box27658_1_gram62_run32 : Option (Grid 12) := box27658_1_gram62_run32Rows.map Grid.ofRows
private theorem box27658_1_gram62_run32_eq : (box27658_1_gram62_run0.bind (run row27658Orientation.signs 15 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296)) = box27658_1_gram62_run32 := by decide +kernel

private theorem box27658_1_gram62_run : box27658_1_gram58_right.bind (run row27658Orientation.signs 47 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296b284b18492536132b28150715321b690b29092708270b170974095406120b0845074b08380736073807276325471827152714271507140714251327021707310) = box27658_1_gram62_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296b284b18492536132b28150715321b690b29092708270b170974095406120b0845074b08380736073807276325471827152714271507140714251327021707310 box27658_1_gram62_run0_eq (box27658_1_gram62_run32_eq)

def box27658_1_gram62 : Tree 12 := .close 47 0xb2a5a26565939563526395626352b521954065bab2964051b621b540b296b284b18492536132b28150715321b690b29092708270b170974095406120b0845074b08380736073807276325471827152714271507140714251327021707310
private theorem box27658_1_gram62_checked : box27658_1_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram62_run (by decide +kernel)

def box27658_1_gram58 : Tree 12 := .split 7 0x7692927097402130407132707310 1 7 (-92957594060868) box27658_1_gram59 box27658_1_gram62
private theorem box27658_1_gram58_checked : box27658_1_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram58_run box27658_1_gram58_left_eq box27658_1_gram58_right_eq box27658_1_gram59_checked box27658_1_gram62_checked

private def box27658_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram57_right.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27658_1_gram63_run0 : Option (Grid 12) := box27658_1_gram63_run0Rows.map Grid.ofRows
private theorem box27658_1_gram63_run0_eq : (box27658_1_gram57_right.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_1_gram63_run0 := by decide +kernel

private theorem box27658_1_gram63_run : box27658_1_gram57_right.bind (run row27658Orientation.signs 2 0x43505071) = box27658_1_gram63_run0 :=
  box27658_1_gram63_run0_eq

private def box27658_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram63_run0 0 0 1 7 (-92957594060868) false).map Grid.toRows)
private def box27658_1_gram63_left : Option (Grid 12) := box27658_1_gram63_leftRows.map Grid.ofRows
private theorem box27658_1_gram63_left_eq : splitChild? row27658Orientation.signs box27658_1_gram63_run0 0 0 1 7 (-92957594060868) false = box27658_1_gram63_left := by decide +kernel

private def box27658_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram63_run0 0 0 1 7 (-92957594060868) true).map Grid.toRows)
private def box27658_1_gram63_right : Option (Grid 12) := box27658_1_gram63_rightRows.map Grid.ofRows
private theorem box27658_1_gram63_right_eq : splitChild? row27658Orientation.signs box27658_1_gram63_run0 0 0 1 7 (-92957594060868) true = box27658_1_gram63_right := by decide +kernel

private def box27658_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram63_left.bind (run row27658Orientation.signs 14 0x95409140b083425353414031b3845471437180715071437032707310))).map Grid.toRows)
private def box27658_1_gram64_run0 : Option (Grid 12) := box27658_1_gram64_run0Rows.map Grid.ofRows
private theorem box27658_1_gram64_run0_eq : (box27658_1_gram63_left.bind (run row27658Orientation.signs 14 0x95409140b083425353414031b3845471437180715071437032707310)) = box27658_1_gram64_run0 := by decide +kernel

private theorem box27658_1_gram64_run : box27658_1_gram63_left.bind (run row27658Orientation.signs 14 0x95409140b083425353414031b3845471437180715071437032707310) = box27658_1_gram64_run0 :=
  box27658_1_gram64_run0_eq

private def box27658_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram64_run0 0 0 0 7 (103671056443423) false).map Grid.toRows)
private def box27658_1_gram64_left : Option (Grid 12) := box27658_1_gram64_leftRows.map Grid.ofRows
private theorem box27658_1_gram64_left_eq : splitChild? row27658Orientation.signs box27658_1_gram64_run0 0 0 0 7 (103671056443423) false = box27658_1_gram64_left := by decide +kernel

private def box27658_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram64_run0 0 0 0 7 (103671056443423) true).map Grid.toRows)
private def box27658_1_gram64_right : Option (Grid 12) := box27658_1_gram64_rightRows.map Grid.ofRows
private theorem box27658_1_gram64_right_eq : splitChild? row27658Orientation.signs box27658_1_gram64_run0 0 0 0 7 (103671056443423) true = box27658_1_gram64_right := by decide +kernel

private def box27658_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram64_left.bind (run row27658Orientation.signs 6 0xb5935341b540b38443717310))).map Grid.toRows)
private def box27658_1_gram65_run0 : Option (Grid 12) := box27658_1_gram65_run0Rows.map Grid.ofRows
private theorem box27658_1_gram65_run0_eq : (box27658_1_gram64_left.bind (run row27658Orientation.signs 6 0xb5935341b540b38443717310)) = box27658_1_gram65_run0 := by decide +kernel

private theorem box27658_1_gram65_run : box27658_1_gram64_left.bind (run row27658Orientation.signs 6 0xb5935341b540b38443717310) = box27658_1_gram65_run0 :=
  box27658_1_gram65_run0_eq

private def box27658_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram65_run0 0 0 1 7 (-98548798334527) false).map Grid.toRows)
private def box27658_1_gram65_left : Option (Grid 12) := box27658_1_gram65_leftRows.map Grid.ofRows
private theorem box27658_1_gram65_left_eq : splitChild? row27658Orientation.signs box27658_1_gram65_run0 0 0 1 7 (-98548798334527) false = box27658_1_gram65_left := by decide +kernel

private def box27658_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram65_run0 0 0 1 7 (-98548798334527) true).map Grid.toRows)
private def box27658_1_gram65_right : Option (Grid 12) := box27658_1_gram65_rightRows.map Grid.ofRows
private theorem box27658_1_gram65_right_eq : splitChild? row27658Orientation.signs box27658_1_gram65_run0 0 0 1 7 (-98548798334527) true = box27658_1_gram65_right := by decide +kernel

private def box27658_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram65_left.bind (run row27658Orientation.signs 32 0xa26565a3a2536532a351a3b9a9b6b376b6a5a165b5935273b763653261325341b740954065bab6a5b584b384b084657352736173507390537632857184715471437150714071327021707310))).map Grid.toRows)
private def box27658_1_gram66_run0 : Option (Grid 12) := box27658_1_gram66_run0Rows.map Grid.ofRows
private theorem box27658_1_gram66_run0_eq : (box27658_1_gram65_left.bind (run row27658Orientation.signs 32 0xa26565a3a2536532a351a3b9a9b6b376b6a5a165b5935273b763653261325341b740954065bab6a5b584b384b084657352736173507390537632857184715471437150714071327021707310)) = box27658_1_gram66_run0 := by decide +kernel

private def box27658_1_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram66_run0.bind (run row27658Orientation.signs 6 0xa26565a3a2536532a351a3b9))).map Grid.toRows)
private def box27658_1_gram66_run32 : Option (Grid 12) := box27658_1_gram66_run32Rows.map Grid.ofRows
private theorem box27658_1_gram66_run32_eq : (box27658_1_gram66_run0.bind (run row27658Orientation.signs 6 0xa26565a3a2536532a351a3b9)) = box27658_1_gram66_run32 := by decide +kernel

private theorem box27658_1_gram66_run : box27658_1_gram65_left.bind (run row27658Orientation.signs 38 0xa26565a3a2536532a351a3b9a9b6b376b6a5a165b5935273b763653261325341b740954065bab6a5b584b384b084657352736173507390537632857184715471437150714071327021707310) = box27658_1_gram66_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xa26565a3a2536532a351a3b9a9b6b376b6a5a165b5935273b763653261325341b740954065bab6a5b584b384b084657352736173507390537632857184715471437150714071327021707310 box27658_1_gram66_run0_eq (box27658_1_gram66_run32_eq)

def box27658_1_gram66 : Tree 12 := .close 38 0xa26565a3a2536532a351a3b9a9b6b376b6a5a165b5935273b763653261325341b740954065bab6a5b584b384b084657352736173507390537632857184715471437150714071327021707310
private theorem box27658_1_gram66_checked : box27658_1_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram66_run (by decide +kernel)

private def box27658_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram65_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a5b184b673925365326132527153418270b1702170b740b5409540b0846173217380737632847154714371407132707310))).map Grid.toRows)
private def box27658_1_gram67_run0 : Option (Grid 12) := box27658_1_gram67_run0Rows.map Grid.ofRows
private theorem box27658_1_gram67_run0_eq : (box27658_1_gram65_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a5b184b673925365326132527153418270b1702170b740b5409540b0846173217380737632847154714371407132707310)) = box27658_1_gram67_run0 := by decide +kernel

private theorem box27658_1_gram67_run : box27658_1_gram65_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a5b184b673925365326132527153418270b1702170b740b5409540b0846173217380737632847154714371407132707310) = box27658_1_gram67_run0 :=
  box27658_1_gram67_run0_eq

def box27658_1_gram67 : Tree 12 := .close 28 0x21b8b296b176b6a5b184b673925365326132527153418270b1702170b740b5409540b0846173217380737632847154714371407132707310
private theorem box27658_1_gram67_checked : box27658_1_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram67_run (by decide +kernel)

def box27658_1_gram65 : Tree 12 := .split 6 0xb5935341b540b38443717310 1 7 (-98548798334527) box27658_1_gram66 box27658_1_gram67
private theorem box27658_1_gram65_checked : box27658_1_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram65_run box27658_1_gram65_left_eq box27658_1_gram65_right_eq box27658_1_gram66_checked box27658_1_gram67_checked

private def box27658_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram64_right.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a35165baa9b6b6a5a1652174b593653242709740954065bab593b193527391735073905353414031827097409540b384617350739053763243718071507132707310))).map Grid.toRows)
private def box27658_1_gram68_run0 : Option (Grid 12) := box27658_1_gram68_run0Rows.map Grid.ofRows
private theorem box27658_1_gram68_run0_eq : (box27658_1_gram64_right.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a35165baa9b6b6a5a1652174b593653242709740954065bab593b193527391735073905353414031827097409540b384617350739053763243718071507132707310)) = box27658_1_gram68_run0 := by decide +kernel

private def box27658_1_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram68_run0.bind (run row27658Orientation.signs 23 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a351))).map Grid.toRows)
private def box27658_1_gram68_run32 : Option (Grid 12) := box27658_1_gram68_run32Rows.map Grid.ofRows
private theorem box27658_1_gram68_run32_eq : (box27658_1_gram68_run0.bind (run row27658Orientation.signs 23 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a351)) = box27658_1_gram68_run32 := by decide +kernel

private theorem box27658_1_gram68_run : box27658_1_gram64_right.bind (run row27658Orientation.signs 55 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a35165baa9b6b6a5a1652174b593653242709740954065bab593b193527391735073905353414031827097409540b384617350739053763243718071507132707310) = box27658_1_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a35165baa9b6b6a5a1652174b593653242709740954065bab593b193527391735073905353414031827097409540b384617350739053763243718071507132707310 box27658_1_gram68_run0_eq (box27658_1_gram68_run32_eq)

def box27658_1_gram68 : Tree 12 := .close 55 0x21b8b1a7a796b7a5b2a5b1a5a975a175b593a763a263a753b352a352a3b9b287a9b6b2a6a296b6a5b7639253a35165baa9b6b6a5a1652174b593653242709740954065bab593b193527391735073905353414031827097409540b384617350739053763243718071507132707310
private theorem box27658_1_gram68_checked : box27658_1_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram68_run (by decide +kernel)

def box27658_1_gram64 : Tree 12 := .split 14 0x95409140b083425353414031b3845471437180715071437032707310 0 7 (103671056443423) box27658_1_gram65 box27658_1_gram68
private theorem box27658_1_gram64_checked : box27658_1_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram64_run box27658_1_gram64_left_eq box27658_1_gram64_right_eq box27658_1_gram65_checked box27658_1_gram68_checked

private def box27658_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram63_right.bind (run row27658Orientation.signs 13 0xb083b38443502130807342536152653285715471437132707310))).map Grid.toRows)
private def box27658_1_gram69_run0 : Option (Grid 12) := box27658_1_gram69_run0Rows.map Grid.ofRows
private theorem box27658_1_gram69_run0_eq : (box27658_1_gram63_right.bind (run row27658Orientation.signs 13 0xb083b38443502130807342536152653285715471437132707310)) = box27658_1_gram69_run0 := by decide +kernel

private theorem box27658_1_gram69_run : box27658_1_gram63_right.bind (run row27658Orientation.signs 13 0xb083b38443502130807342536152653285715471437132707310) = box27658_1_gram69_run0 :=
  box27658_1_gram69_run0_eq

private def box27658_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram69_run0 0 0 0 7 (103671056443423) false).map Grid.toRows)
private def box27658_1_gram69_left : Option (Grid 12) := box27658_1_gram69_leftRows.map Grid.ofRows
private theorem box27658_1_gram69_left_eq : splitChild? row27658Orientation.signs box27658_1_gram69_run0 0 0 0 7 (103671056443423) false = box27658_1_gram69_left := by decide +kernel

private def box27658_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram69_run0 0 0 0 7 (103671056443423) true).map Grid.toRows)
private def box27658_1_gram69_right : Option (Grid 12) := box27658_1_gram69_rightRows.map Grid.ofRows
private theorem box27658_1_gram69_right_eq : splitChild? row27658Orientation.signs box27658_1_gram69_run0 0 0 0 7 (103671056443423) true = box27658_1_gram69_right := by decide +kernel

private def box27658_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram69_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab296b6a5b284b184b673925365328132b2818471532182704270b170b740b5409540b384b0845074b283807380727632813261324371827152714071327021707310))).map Grid.toRows)
private def box27658_1_gram70_run0 : Option (Grid 12) := box27658_1_gram70_run0Rows.map Grid.ofRows
private theorem box27658_1_gram70_run0_eq : (box27658_1_gram69_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab296b6a5b284b184b673925365328132b2818471532182704270b170b740b5409540b384b0845074b283807380727632813261324371827152714071327021707310)) = box27658_1_gram70_run0 := by decide +kernel

private def box27658_1_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram70_run0.bind (run row27658Orientation.signs 5 0xb162b152615265bab296))).map Grid.toRows)
private def box27658_1_gram70_run32 : Option (Grid 12) := box27658_1_gram70_run32Rows.map Grid.ofRows
private theorem box27658_1_gram70_run32_eq : (box27658_1_gram70_run0.bind (run row27658Orientation.signs 5 0xb162b152615265bab296)) = box27658_1_gram70_run32 := by decide +kernel

private theorem box27658_1_gram70_run : box27658_1_gram69_left.bind (run row27658Orientation.signs 37 0xb162b152615265bab296b6a5b284b184b673925365328132b2818471532182704270b170b740b5409540b384b0845074b283807380727632813261324371827152714071327021707310) = box27658_1_gram70_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb162b152615265bab296b6a5b284b184b673925365328132b2818471532182704270b170b740b5409540b384b0845074b283807380727632813261324371827152714071327021707310 box27658_1_gram70_run0_eq (box27658_1_gram70_run32_eq)

def box27658_1_gram70 : Tree 12 := .close 37 0xb162b152615265bab296b6a5b284b184b673925365328132b2818471532182704270b170b740b5409540b384b0845074b283807380727632813261324371827152714071327021707310
private theorem box27658_1_gram70_checked : box27658_1_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram69_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram70_run (by decide +kernel)

private def box27658_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram69_right.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a59253905398709740954065bab6738673905386326532827152715341862182702170b740b54095402130b384b08450746173807386727632437180715071407132707310))).map Grid.toRows)
private def box27658_1_gram71_run0 : Option (Grid 12) := box27658_1_gram71_run0Rows.map Grid.ofRows
private theorem box27658_1_gram71_run0_eq : (box27658_1_gram69_right.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a59253905398709740954065bab6738673905386326532827152715341862182702170b740b54095402130b384b08450746173807386727632437180715071407132707310)) = box27658_1_gram71_run0 := by decide +kernel

private def box27658_1_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram71_run0.bind (run row27658Orientation.signs 17 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a592539053))).map Grid.toRows)
private def box27658_1_gram71_run32 : Option (Grid 12) := box27658_1_gram71_run32Rows.map Grid.ofRows
private theorem box27658_1_gram71_run32_eq : (box27658_1_gram71_run0.bind (run row27658Orientation.signs 17 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a592539053)) = box27658_1_gram71_run32 := by decide +kernel

private theorem box27658_1_gram71_run : box27658_1_gram69_right.bind (run row27658Orientation.signs 49 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a59253905398709740954065bab6738673905386326532827152715341862182702170b740b54095402130b384b08450746173807386727632437180715071407132707310) = box27658_1_gram71_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a59253905398709740954065bab6738673905386326532827152715341862182702170b740b54095402130b384b08450746173807386727632437180715071407132707310 box27658_1_gram71_run0_eq (box27658_1_gram71_run32_eq)

def box27658_1_gram71 : Tree 12 := .close 49 0x52b885b7b587b5a6b796b296b6a5b593b68392709740954086b9b376b6a59253905398709740954065bab6738673905386326532827152715341862182702170b740b54095402130b384b08450746173807386727632437180715071407132707310
private theorem box27658_1_gram71_checked : box27658_1_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram69_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram71_run (by decide +kernel)

def box27658_1_gram69 : Tree 12 := .split 13 0xb083b38443502130807342536152653285715471437132707310 0 7 (103671056443423) box27658_1_gram70 box27658_1_gram71
private theorem box27658_1_gram69_checked : box27658_1_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram69_run box27658_1_gram69_left_eq box27658_1_gram69_right_eq box27658_1_gram70_checked box27658_1_gram71_checked

def box27658_1_gram63 : Tree 12 := .split 2 0x43505071 1 7 (-92957594060868) box27658_1_gram64 box27658_1_gram69
private theorem box27658_1_gram63_checked : box27658_1_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram63_run box27658_1_gram63_left_eq box27658_1_gram63_right_eq box27658_1_gram64_checked box27658_1_gram69_checked

def box27658_1_gram57 : Tree 12 := .split 4 0x9753954050717310 0 7 (97738368295837) box27658_1_gram58 box27658_1_gram63
private theorem box27658_1_gram57_checked : box27658_1_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram57_run box27658_1_gram57_left_eq box27658_1_gram57_right_eq box27658_1_gram58_checked box27658_1_gram63_checked

private def box27658_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram56_right.bind (run row27658Orientation.signs 10 0x3210425121702130321021305471327097307310))).map Grid.toRows)
private def box27658_1_gram72_run0 : Option (Grid 12) := box27658_1_gram72_run0Rows.map Grid.ofRows
private theorem box27658_1_gram72_run0_eq : (box27658_1_gram56_right.bind (run row27658Orientation.signs 10 0x3210425121702130321021305471327097307310)) = box27658_1_gram72_run0 := by decide +kernel

private theorem box27658_1_gram72_run : box27658_1_gram56_right.bind (run row27658Orientation.signs 10 0x3210425121702130321021305471327097307310) = box27658_1_gram72_run0 :=
  box27658_1_gram72_run0_eq

private def box27658_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram72_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27658_1_gram72_left : Option (Grid 12) := box27658_1_gram72_leftRows.map Grid.ofRows
private theorem box27658_1_gram72_left_eq : splitChild? row27658Orientation.signs box27658_1_gram72_run0 0 0 0 7 (97738368295837) false = box27658_1_gram72_left := by decide +kernel

private def box27658_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram72_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27658_1_gram72_right : Option (Grid 12) := box27658_1_gram72_rightRows.map Grid.ofRows
private theorem box27658_1_gram72_right_eq : splitChild? row27658Orientation.signs box27658_1_gram72_run0 0 0 0 7 (97738368295837) true = box27658_1_gram72_right := by decide +kernel

private def box27658_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram72_left.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084807392537632b281827150715321b690b29092704270b1709170974095402130732032105087b084b08380737653605365325032407153215021327021707310))).map Grid.toRows)
private def box27658_1_gram73_run0 : Option (Grid 12) := box27658_1_gram73_run0Rows.map Grid.ofRows
private theorem box27658_1_gram73_run0_eq : (box27658_1_gram72_left.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084807392537632b281827150715321b690b29092704270b1709170974095402130732032105087b084b08380737653605365325032407153215021327021707310)) = box27658_1_gram73_run0 := by decide +kernel

private def box27658_1_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram73_run0.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084))).map Grid.toRows)
private def box27658_1_gram73_run32 : Option (Grid 12) := box27658_1_gram73_run32Rows.map Grid.ofRows
private theorem box27658_1_gram73_run32_eq : (box27658_1_gram73_run0.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084)) = box27658_1_gram73_run32 := by decide +kernel

private def box27658_1_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram73_run32.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197))).map Grid.toRows)
private def box27658_1_gram73_run64 : Option (Grid 12) := box27658_1_gram73_run64Rows.map Grid.ofRows
private theorem box27658_1_gram73_run64_eq : (box27658_1_gram73_run32.bind (run row27658Orientation.signs 32 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197)) = box27658_1_gram73_run64 := by decide +kernel

private def box27658_1_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram73_run64.bind (run row27658Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box27658_1_gram73_run96 : Option (Grid 12) := box27658_1_gram73_run96Rows.map Grid.ofRows
private theorem box27658_1_gram73_run96_eq : (box27658_1_gram73_run64.bind (run row27658Orientation.signs 2 0x21b8b296)) = box27658_1_gram73_run96 := by decide +kernel

private theorem box27658_1_gram73_run : box27658_1_gram72_left.bind (run row27658Orientation.signs 98 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084807392537632b281827150715321b690b29092704270b1709170974095402130732032105087b084b08380737653605365325032407153215021327021707310) = box27658_1_gram73_run96 :=
  run_from_eq row27658Orientation.signs 32 66 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084807392537632b281827150715321b690b29092704270b1709170974095402130732032105087b084b08380737653605365325032407153215021327021707310 box27658_1_gram73_run0_eq (run_from_eq row27658Orientation.signs 32 34 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084 box27658_1_gram73_run32_eq (run_from_eq row27658Orientation.signs 32 2 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197 box27658_1_gram73_run64_eq (box27658_1_gram73_run96_eq)))

def box27658_1_gram73 : Tree 12 := .close 98 0x21b8b2969276768381636352b15261528271862165ba86b96197b587b796b2967386b184b68376839283813285718271862176215321b17098407320321086b9b3976197b796807381328271b62176219270b170917098409740213073206197b296b08492537632813261324051b62153215021b690b170321061976097b296b284b084807392537632b281827150715321b690b29092704270b1709170974095402130732032105087b084b08380737653605365325032407153215021327021707310
private theorem box27658_1_gram73_checked : box27658_1_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram72_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram73_run (by decide +kernel)

private def box27658_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram72_right.bind (run row27658Orientation.signs 19 0x6132b2814390b2909740b1403210b397b084b083807376538271807140719270217097407310))).map Grid.toRows)
private def box27658_1_gram74_run0 : Option (Grid 12) := box27658_1_gram74_run0Rows.map Grid.ofRows
private theorem box27658_1_gram74_run0_eq : (box27658_1_gram72_right.bind (run row27658Orientation.signs 19 0x6132b2814390b2909740b1403210b397b084b083807376538271807140719270217097407310)) = box27658_1_gram74_run0 := by decide +kernel

private theorem box27658_1_gram74_run : box27658_1_gram72_right.bind (run row27658Orientation.signs 19 0x6132b2814390b2909740b1403210b397b084b083807376538271807140719270217097407310) = box27658_1_gram74_run0 :=
  box27658_1_gram74_run0_eq

private def box27658_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram74_run0 0 0 1 7 (-70592776966232) false).map Grid.toRows)
private def box27658_1_gram74_left : Option (Grid 12) := box27658_1_gram74_leftRows.map Grid.ofRows
private theorem box27658_1_gram74_left_eq : splitChild? row27658Orientation.signs box27658_1_gram74_run0 0 0 1 7 (-70592776966232) false = box27658_1_gram74_left := by decide +kernel

private def box27658_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram74_run0 0 0 1 7 (-70592776966232) true).map Grid.toRows)
private def box27658_1_gram74_right : Option (Grid 12) := box27658_1_gram74_rightRows.map Grid.ofRows
private theorem box27658_1_gram74_right_eq : splitChild? row27658Orientation.signs box27658_1_gram74_run0 0 0 1 7 (-70592776966232) true = box27658_1_gram74_right := by decide +kernel

private def box27658_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram74_left.bind (run row27658Orientation.signs 32 0xb2a5a2655263b52165bab587b796b296b6216197b296b184917492536132b6909270b170974095406197b284b0845074807360736152763265328571547182715271427140715321327021707310))).map Grid.toRows)
private def box27658_1_gram75_run0 : Option (Grid 12) := box27658_1_gram75_run0Rows.map Grid.ofRows
private theorem box27658_1_gram75_run0_eq : (box27658_1_gram74_left.bind (run row27658Orientation.signs 32 0xb2a5a2655263b52165bab587b796b296b6216197b296b184917492536132b6909270b170974095406197b284b0845074807360736152763265328571547182715271427140715321327021707310)) = box27658_1_gram75_run0 := by decide +kernel

private def box27658_1_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram75_run0.bind (run row27658Orientation.signs 7 0xb2a5a2655263b52165bab587b796))).map Grid.toRows)
private def box27658_1_gram75_run32 : Option (Grid 12) := box27658_1_gram75_run32Rows.map Grid.ofRows
private theorem box27658_1_gram75_run32_eq : (box27658_1_gram75_run0.bind (run row27658Orientation.signs 7 0xb2a5a2655263b52165bab587b796)) = box27658_1_gram75_run32 := by decide +kernel

private theorem box27658_1_gram75_run : box27658_1_gram74_left.bind (run row27658Orientation.signs 39 0xb2a5a2655263b52165bab587b796b296b6216197b296b184917492536132b6909270b170974095406197b284b0845074807360736152763265328571547182715271427140715321327021707310) = box27658_1_gram75_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb2a5a2655263b52165bab587b796b296b6216197b296b184917492536132b6909270b170974095406197b284b0845074807360736152763265328571547182715271427140715321327021707310 box27658_1_gram75_run0_eq (box27658_1_gram75_run32_eq)

def box27658_1_gram75 : Tree 12 := .close 39 0xb2a5a2655263b52165bab587b796b296b6216197b296b184917492536132b6909270b170974095406197b284b0845074807360736152763265328571547182715271427140715321327021707310
private theorem box27658_1_gram75_checked : box27658_1_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram75_run (by decide +kernel)

private def box27658_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram74_right.bind (run row27658Orientation.signs 32 0x732032b8b397b387b796b296928376328271b621b6909270b1709840b740974032106197b296b284b08480736073b643763281324371827142714071923176213270917021707310))).map Grid.toRows)
private def box27658_1_gram76_run0 : Option (Grid 12) := box27658_1_gram76_run0Rows.map Grid.ofRows
private theorem box27658_1_gram76_run0_eq : (box27658_1_gram74_right.bind (run row27658Orientation.signs 32 0x732032b8b397b387b796b296928376328271b621b6909270b1709840b740974032106197b296b284b08480736073b643763281324371827142714071923176213270917021707310)) = box27658_1_gram76_run0 := by decide +kernel

private def box27658_1_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram76_run0.bind (run row27658Orientation.signs 4 0x732032b8b397b387))).map Grid.toRows)
private def box27658_1_gram76_run32 : Option (Grid 12) := box27658_1_gram76_run32Rows.map Grid.ofRows
private theorem box27658_1_gram76_run32_eq : (box27658_1_gram76_run0.bind (run row27658Orientation.signs 4 0x732032b8b397b387)) = box27658_1_gram76_run32 := by decide +kernel

private theorem box27658_1_gram76_run : box27658_1_gram74_right.bind (run row27658Orientation.signs 36 0x732032b8b397b387b796b296928376328271b621b6909270b1709840b740974032106197b296b284b08480736073b643763281324371827142714071923176213270917021707310) = box27658_1_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x732032b8b397b387b796b296928376328271b621b6909270b1709840b740974032106197b296b284b08480736073b643763281324371827142714071923176213270917021707310 box27658_1_gram76_run0_eq (box27658_1_gram76_run32_eq)

def box27658_1_gram76 : Tree 12 := .close 36 0x732032b8b397b387b796b296928376328271b621b6909270b1709840b740974032106197b296b284b08480736073b643763281324371827142714071923176213270917021707310
private theorem box27658_1_gram76_checked : box27658_1_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram76_run (by decide +kernel)

def box27658_1_gram74 : Tree 12 := .split 19 0x6132b2814390b2909740b1403210b397b084b083807376538271807140719270217097407310 1 7 (-70592776966232) box27658_1_gram75 box27658_1_gram76
private theorem box27658_1_gram74_checked : box27658_1_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram74_run box27658_1_gram74_left_eq box27658_1_gram74_right_eq box27658_1_gram75_checked box27658_1_gram76_checked

def box27658_1_gram72 : Tree 12 := .split 10 0x3210425121702130321021305471327097307310 0 7 (97738368295837) box27658_1_gram73 box27658_1_gram74
private theorem box27658_1_gram72_checked : box27658_1_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram56_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram72_run box27658_1_gram72_left_eq box27658_1_gram72_right_eq box27658_1_gram73_checked box27658_1_gram74_checked

def box27658_1_gram56 : Tree 12 := .split 0 0x0 1 7 (-81775185513550) box27658_1_gram57 box27658_1_gram72
theorem box27658_1_gram56_checked : box27658_1_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram56_run box27658_1_gram56_left_eq box27658_1_gram56_right_eq box27658_1_gram57_checked box27658_1_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
