module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1252_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram1253_run0 : Option (Grid 12) := box27686_25_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1253_run0_eq : (box27686_25_gram1252_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram1253_run0 := by decide +kernel

private theorem box27686_25_gram1253_run : box27686_25_gram1252_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram1253_run0 :=
  box27686_25_gram1253_run0_eq

private def box27686_25_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1253_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1253_left : Option (Grid 12) := box27686_25_gram1253_leftRows.map Grid.ofRows
private theorem box27686_25_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1253_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1253_left := by decide +kernel

private def box27686_25_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1253_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1253_right : Option (Grid 12) := box27686_25_gram1253_rightRows.map Grid.ofRows
private theorem box27686_25_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1253_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1253_right := by decide +kernel

private def box27686_25_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1253_left.bind (run row27686Orientation.signs 7 0x978398308173807387a176537031))).map Grid.toRows)
private def box27686_25_gram1254_run0 : Option (Grid 12) := box27686_25_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1254_run0_eq : (box27686_25_gram1253_left.bind (run row27686Orientation.signs 7 0x978398308173807387a176537031)) = box27686_25_gram1254_run0 := by decide +kernel

private theorem box27686_25_gram1254_run : box27686_25_gram1253_left.bind (run row27686Orientation.signs 7 0x978398308173807387a176537031) = box27686_25_gram1254_run0 :=
  box27686_25_gram1254_run0_eq

private def box27686_25_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1254_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1254_left : Option (Grid 12) := box27686_25_gram1254_leftRows.map Grid.ofRows
private theorem box27686_25_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1254_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1254_left := by decide +kernel

private def box27686_25_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1254_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1254_right : Option (Grid 12) := box27686_25_gram1254_rightRows.map Grid.ofRows
private theorem box27686_25_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1254_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1254_right := by decide +kernel

private def box27686_25_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1254_left.bind (run row27686Orientation.signs 19 0x81748493817387a19871437171949174819397839183817387a14391987191749173817387a1))).map Grid.toRows)
private def box27686_25_gram1255_run0 : Option (Grid 12) := box27686_25_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1255_run0_eq : (box27686_25_gram1254_left.bind (run row27686Orientation.signs 19 0x81748493817387a19871437171949174819397839183817387a14391987191749173817387a1)) = box27686_25_gram1255_run0 := by decide +kernel

private theorem box27686_25_gram1255_run : box27686_25_gram1254_left.bind (run row27686Orientation.signs 19 0x81748493817387a19871437171949174819397839183817387a14391987191749173817387a1) = box27686_25_gram1255_run0 :=
  box27686_25_gram1255_run0_eq

def box27686_25_gram1255 : Tree 12 := .close 19 0x81748493817387a19871437171949174819397839183817387a14391987191749173817387a1
private theorem box27686_25_gram1255_checked : box27686_25_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1255_run (by decide +kernel)

private def box27686_25_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1254_right.bind (run row27686Orientation.signs 13 0x81736372847163717653637287a1537132706072407175417031))).map Grid.toRows)
private def box27686_25_gram1256_run0 : Option (Grid 12) := box27686_25_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1256_run0_eq : (box27686_25_gram1254_right.bind (run row27686Orientation.signs 13 0x81736372847163717653637287a1537132706072407175417031)) = box27686_25_gram1256_run0 := by decide +kernel

private theorem box27686_25_gram1256_run : box27686_25_gram1254_right.bind (run row27686Orientation.signs 13 0x81736372847163717653637287a1537132706072407175417031) = box27686_25_gram1256_run0 :=
  box27686_25_gram1256_run0_eq

private def box27686_25_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1256_run0 0 0 1 10 (38475957199675) false).map Grid.toRows)
private def box27686_25_gram1256_left : Option (Grid 12) := box27686_25_gram1256_leftRows.map Grid.ofRows
private theorem box27686_25_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1256_run0 0 0 1 10 (38475957199675) false = box27686_25_gram1256_left := by decide +kernel

private def box27686_25_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1256_run0 0 0 1 10 (38475957199675) true).map Grid.toRows)
private def box27686_25_gram1256_right : Option (Grid 12) := box27686_25_gram1256_rightRows.map Grid.ofRows
private theorem box27686_25_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1256_run0 0 0 1 10 (38475957199675) true = box27686_25_gram1256_right := by decide +kernel

private def box27686_25_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1256_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858573b25387a18541849098408640b58664a586738573827352738173a653763287a184a140815371a45185417541849063709840b3a8638760876375867381738073765387a175a184a154a1a471a371a451))).map Grid.toRows)
private def box27686_25_gram1257_run0 : Option (Grid 12) := box27686_25_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1257_run0_eq : (box27686_25_gram1256_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858573b25387a18541849098408640b58664a586738573827352738173a653763287a184a140815371a45185417541849063709840b3a8638760876375867381738073765387a175a184a154a1a471a371a451)) = box27686_25_gram1257_run0 := by decide +kernel

private def box27686_25_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1257_run0.bind (run row27686Orientation.signs 14 0x31203287218782b6b2858573b25387a18541849098408640b58664a5))).map Grid.toRows)
private def box27686_25_gram1257_run32 : Option (Grid 12) := box27686_25_gram1257_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1257_run32_eq : (box27686_25_gram1257_run0.bind (run row27686Orientation.signs 14 0x31203287218782b6b2858573b25387a18541849098408640b58664a5)) = box27686_25_gram1257_run32 := by decide +kernel

private theorem box27686_25_gram1257_run : box27686_25_gram1256_left.bind (run row27686Orientation.signs 46 0x31203287218782b6b2858573b25387a18541849098408640b58664a586738573827352738173a653763287a184a140815371a45185417541849063709840b3a8638760876375867381738073765387a175a184a154a1a471a371a451) = box27686_25_gram1257_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x31203287218782b6b2858573b25387a18541849098408640b58664a586738573827352738173a653763287a184a140815371a45185417541849063709840b3a8638760876375867381738073765387a175a184a154a1a471a371a451 box27686_25_gram1257_run0_eq (box27686_25_gram1257_run32_eq)

def box27686_25_gram1257 : Tree 12 := .close 46 0x31203287218782b6b2858573b25387a18541849098408640b58664a586738573827352738173a653763287a184a140815371a45185417541849063709840b3a8638760876375867381738073765387a175a184a154a1a471a371a451
private theorem box27686_25_gram1257_checked : box27686_25_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1256_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1257_run (by decide +kernel)

private def box27686_25_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1256_right.bind (run row27686Orientation.signs 32 0x63877632638776326387763263877632638763a8a6858573a653765387a185a163708640608764a5a653765340818571547153718490637081738073765387a175a184a1a471a371))).map Grid.toRows)
private def box27686_25_gram1258_run0 : Option (Grid 12) := box27686_25_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1258_run0_eq : (box27686_25_gram1256_right.bind (run row27686Orientation.signs 32 0x63877632638776326387763263877632638763a8a6858573a653765387a185a163708640608764a5a653765340818571547153718490637081738073765387a175a184a1a471a371)) = box27686_25_gram1258_run0 := by decide +kernel

private def box27686_25_gram1258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1258_run0.bind (run row27686Orientation.signs 4 0x6387763263877632))).map Grid.toRows)
private def box27686_25_gram1258_run32 : Option (Grid 12) := box27686_25_gram1258_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1258_run32_eq : (box27686_25_gram1258_run0.bind (run row27686Orientation.signs 4 0x6387763263877632)) = box27686_25_gram1258_run32 := by decide +kernel

private theorem box27686_25_gram1258_run : box27686_25_gram1256_right.bind (run row27686Orientation.signs 36 0x63877632638776326387763263877632638763a8a6858573a653765387a185a163708640608764a5a653765340818571547153718490637081738073765387a175a184a1a471a371) = box27686_25_gram1258_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63877632638776326387763263877632638763a8a6858573a653765387a185a163708640608764a5a653765340818571547153718490637081738073765387a175a184a1a471a371 box27686_25_gram1258_run0_eq (box27686_25_gram1258_run32_eq)

private def box27686_25_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1258_run32 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram1258_left : Option (Grid 12) := box27686_25_gram1258_leftRows.map Grid.ofRows
private theorem box27686_25_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1258_run32 0 0 3 7 (72814261636184) false = box27686_25_gram1258_left := by decide +kernel

private def box27686_25_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1258_run32 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram1258_right : Option (Grid 12) := box27686_25_gram1258_rightRows.map Grid.ofRows
private theorem box27686_25_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1258_run32 0 0 3 7 (72814261636184) true = box27686_25_gram1258_right := by decide +kernel

private def box27686_25_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1258_left.bind (run row27686Orientation.signs 27 0x31203287218782b6b285867385735263b25387a185a163703210b3a86387b5868673857382735273817321737632a371537170313270))).map Grid.toRows)
private def box27686_25_gram1259_run0 : Option (Grid 12) := box27686_25_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1259_run0_eq : (box27686_25_gram1258_left.bind (run row27686Orientation.signs 27 0x31203287218782b6b285867385735263b25387a185a163703210b3a86387b5868673857382735273817321737632a371537170313270)) = box27686_25_gram1259_run0 := by decide +kernel

private theorem box27686_25_gram1259_run : box27686_25_gram1258_left.bind (run row27686Orientation.signs 27 0x31203287218782b6b285867385735263b25387a185a163703210b3a86387b5868673857382735273817321737632a371537170313270) = box27686_25_gram1259_run0 :=
  box27686_25_gram1259_run0_eq

def box27686_25_gram1259 : Tree 12 := .close 27 0x31203287218782b6b285867385735263b25387a185a163703210b3a86387b5868673857382735273817321737632a371537170313270
private theorem box27686_25_gram1259_checked : box27686_25_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1258_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1259_run (by decide +kernel)

private def box27686_25_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1258_right.bind (run row27686Orientation.signs 20 0x31203287218782b6b2858673b253763287a163703270b3a8b5868673857382735273817370316370))).map Grid.toRows)
private def box27686_25_gram1260_run0 : Option (Grid 12) := box27686_25_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1260_run0_eq : (box27686_25_gram1258_right.bind (run row27686Orientation.signs 20 0x31203287218782b6b2858673b253763287a163703270b3a8b5868673857382735273817370316370)) = box27686_25_gram1260_run0 := by decide +kernel

private theorem box27686_25_gram1260_run : box27686_25_gram1258_right.bind (run row27686Orientation.signs 20 0x31203287218782b6b2858673b253763287a163703270b3a8b5868673857382735273817370316370) = box27686_25_gram1260_run0 :=
  box27686_25_gram1260_run0_eq

def box27686_25_gram1260 : Tree 12 := .close 20 0x31203287218782b6b2858673b253763287a163703270b3a8b5868673857382735273817370316370
private theorem box27686_25_gram1260_checked : box27686_25_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1258_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1260_run (by decide +kernel)

def box27686_25_gram1258 : Tree 12 := .split 36 0x63877632638776326387763263877632638763a8a6858573a653765387a185a163708640608764a5a653765340818571547153718490637081738073765387a175a184a1a471a371 3 7 (72814261636184) box27686_25_gram1259 box27686_25_gram1260
private theorem box27686_25_gram1258_checked : box27686_25_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1256_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1258_run box27686_25_gram1258_left_eq box27686_25_gram1258_right_eq box27686_25_gram1259_checked box27686_25_gram1260_checked

def box27686_25_gram1256 : Tree 12 := .split 13 0x81736372847163717653637287a1537132706072407175417031 1 10 (38475957199675) box27686_25_gram1257 box27686_25_gram1258
private theorem box27686_25_gram1256_checked : box27686_25_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1254_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1256_run box27686_25_gram1256_left_eq box27686_25_gram1256_right_eq box27686_25_gram1257_checked box27686_25_gram1258_checked

def box27686_25_gram1254 : Tree 12 := .split 7 0x978398308173807387a176537031 1 7 (-38475957199676) box27686_25_gram1255 box27686_25_gram1256
private theorem box27686_25_gram1254_checked : box27686_25_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1254_run box27686_25_gram1254_left_eq box27686_25_gram1254_right_eq box27686_25_gram1255_checked box27686_25_gram1256_checked

private def box27686_25_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1253_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031))).map Grid.toRows)
private def box27686_25_gram1261_run0 : Option (Grid 12) := box27686_25_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1261_run0_eq : (box27686_25_gram1253_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031)) = box27686_25_gram1261_run0 := by decide +kernel

private theorem box27686_25_gram1261_run : box27686_25_gram1253_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031) = box27686_25_gram1261_run0 :=
  box27686_25_gram1261_run0_eq

private def box27686_25_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1261_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1261_left : Option (Grid 12) := box27686_25_gram1261_leftRows.map Grid.ofRows
private theorem box27686_25_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1261_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1261_left := by decide +kernel

private def box27686_25_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1261_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1261_right : Option (Grid 12) := box27686_25_gram1261_rightRows.map Grid.ofRows
private theorem box27686_25_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1261_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1261_right := by decide +kernel

private def box27686_25_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1261_left.bind (run row27686Orientation.signs 16 0x87a18791974171949174819397839183817387a1987197419174918391738173))).map Grid.toRows)
private def box27686_25_gram1262_run0 : Option (Grid 12) := box27686_25_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1262_run0_eq : (box27686_25_gram1261_left.bind (run row27686Orientation.signs 16 0x87a18791974171949174819397839183817387a1987197419174918391738173)) = box27686_25_gram1262_run0 := by decide +kernel

private theorem box27686_25_gram1262_run : box27686_25_gram1261_left.bind (run row27686Orientation.signs 16 0x87a18791974171949174819397839183817387a1987197419174918391738173) = box27686_25_gram1262_run0 :=
  box27686_25_gram1262_run0_eq

def box27686_25_gram1262 : Tree 12 := .close 16 0x87a18791974171949174819397839183817387a1987197419174918391738173
private theorem box27686_25_gram1262_checked : box27686_25_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1262_run (by decide +kernel)

private def box27686_25_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1261_right.bind (run row27686Orientation.signs 9 0x8473765343903270607287a1437140717031))).map Grid.toRows)
private def box27686_25_gram1263_run0 : Option (Grid 12) := box27686_25_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1263_run0_eq : (box27686_25_gram1261_right.bind (run row27686Orientation.signs 9 0x8473765343903270607287a1437140717031)) = box27686_25_gram1263_run0 := by decide +kernel

private theorem box27686_25_gram1263_run : box27686_25_gram1261_right.bind (run row27686Orientation.signs 9 0x8473765343903270607287a1437140717031) = box27686_25_gram1263_run0 :=
  box27686_25_gram1263_run0_eq

private def box27686_25_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1263_run0 0 0 1 10 (38475957199675) false).map Grid.toRows)
private def box27686_25_gram1263_left : Option (Grid 12) := box27686_25_gram1263_leftRows.map Grid.ofRows
private theorem box27686_25_gram1263_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1263_run0 0 0 1 10 (38475957199675) false = box27686_25_gram1263_left := by decide +kernel

private def box27686_25_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1263_run0 0 0 1 10 (38475957199675) true).map Grid.toRows)
private def box27686_25_gram1263_right : Option (Grid 12) := box27686_25_gram1263_rightRows.map Grid.ofRows
private theorem box27686_25_gram1263_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1263_run0 0 0 1 10 (38475957199675) true = box27686_25_gram1263_right := by decide +kernel

private def box27686_25_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1263_left.bind (run row27686Orientation.signs 32 0x108381a28072a27121303287218782b6b285b25387a18640b398b58640818541849098408640608764a5857382735273a65384a140815371a45175418490637081738073765387a175a184a154a1a471a371a4516370))).map Grid.toRows)
private def box27686_25_gram1264_run0 : Option (Grid 12) := box27686_25_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1264_run0_eq : (box27686_25_gram1263_left.bind (run row27686Orientation.signs 32 0x108381a28072a27121303287218782b6b285b25387a18640b398b58640818541849098408640608764a5857382735273a65384a140815371a45175418490637081738073765387a175a184a154a1a471a371a4516370)) = box27686_25_gram1264_run0 := by decide +kernel

private def box27686_25_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1264_run0.bind (run row27686Orientation.signs 11 0x108381a28072a27121303287218782b6b285b25387a1))).map Grid.toRows)
private def box27686_25_gram1264_run32 : Option (Grid 12) := box27686_25_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1264_run32_eq : (box27686_25_gram1264_run0.bind (run row27686Orientation.signs 11 0x108381a28072a27121303287218782b6b285b25387a1)) = box27686_25_gram1264_run32 := by decide +kernel

private theorem box27686_25_gram1264_run : box27686_25_gram1263_left.bind (run row27686Orientation.signs 43 0x108381a28072a27121303287218782b6b285b25387a18640b398b58640818541849098408640608764a5857382735273a65384a140815371a45175418490637081738073765387a175a184a154a1a471a371a4516370) = box27686_25_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x108381a28072a27121303287218782b6b285b25387a18640b398b58640818541849098408640608764a5857382735273a65384a140815371a45175418490637081738073765387a175a184a154a1a471a371a4516370 box27686_25_gram1264_run0_eq (box27686_25_gram1264_run32_eq)

def box27686_25_gram1264 : Tree 12 := .close 43 0x108381a28072a27121303287218782b6b285b25387a18640b398b58640818541849098408640608764a5857382735273a65384a140815371a45175418490637081738073765387a175a184a154a1a471a371a4516370
private theorem box27686_25_gram1264_checked : box27686_25_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1263_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1264_run (by decide +kernel)

private def box27686_25_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1263_right.bind (run row27686Orientation.signs 32 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a6718490637098408640608764a59173817361738073a65376534081849063706087765387a184a140815471537184906370617581738073765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_25_gram1265_run0 : Option (Grid 12) := box27686_25_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1265_run0_eq : (box27686_25_gram1263_right.bind (run row27686Orientation.signs 32 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a6718490637098408640608764a59173817361738073a65376534081849063706087765387a184a140815471537184906370617581738073765387a175a184a1a471a3716370)) = box27686_25_gram1265_run0 := by decide +kernel

private def box27686_25_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1265_run0.bind (run row27686Orientation.signs 32 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a67184906370))).map Grid.toRows)
private def box27686_25_gram1265_run32 : Option (Grid 12) := box27686_25_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1265_run32_eq : (box27686_25_gram1265_run0.bind (run row27686Orientation.signs 32 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a67184906370)) = box27686_25_gram1265_run32 := by decide +kernel

private def box27686_25_gram1265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1265_run32.bind (run row27686Orientation.signs 5 0x63876087763263706387))).map Grid.toRows)
private def box27686_25_gram1265_run64 : Option (Grid 12) := box27686_25_gram1265_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1265_run64_eq : (box27686_25_gram1265_run32.bind (run row27686Orientation.signs 5 0x63876087763263706387)) = box27686_25_gram1265_run64 := by decide +kernel

private theorem box27686_25_gram1265_run : box27686_25_gram1263_right.bind (run row27686Orientation.signs 69 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a6718490637098408640608764a59173817361738073a65376534081849063706087765387a184a140815471537184906370617581738073765387a175a184a1a471a3716370) = box27686_25_gram1265_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a6718490637098408640608764a59173817361738073a65376534081849063706087765387a184a140815471537184906370617581738073765387a175a184a1a471a3716370 box27686_25_gram1265_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a67184906370 box27686_25_gram1265_run32_eq (box27686_25_gram1265_run64_eq))

private def box27686_25_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1265_run64 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1265_left : Option (Grid 12) := box27686_25_gram1265_leftRows.map Grid.ofRows
private theorem box27686_25_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1265_run64 0 0 3 7 (84620895400745) false = box27686_25_gram1265_left := by decide +kernel

private def box27686_25_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1265_run64 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1265_right : Option (Grid 12) := box27686_25_gram1265_rightRows.map Grid.ofRows
private theorem box27686_25_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1265_run64 0 0 3 7 (84620895400745) true = box27686_25_gram1265_right := by decide +kernel

private def box27686_25_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1265_left.bind (run row27686Orientation.signs 32 0x807370828072703287a132718721213032103287218782b6b2858673827381738073b253763287a185a16387b58686738573527381732173763287a163703270b3a8638760878173807360727632a3715371703163703270))).map Grid.toRows)
private def box27686_25_gram1266_run0 : Option (Grid 12) := box27686_25_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1266_run0_eq : (box27686_25_gram1265_left.bind (run row27686Orientation.signs 32 0x807370828072703287a132718721213032103287218782b6b2858673827381738073b253763287a185a16387b58686738573527381732173763287a163703270b3a8638760878173807360727632a3715371703163703270)) = box27686_25_gram1266_run0 := by decide +kernel

private def box27686_25_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1266_run0.bind (run row27686Orientation.signs 12 0x807370828072703287a132718721213032103287218782b6))).map Grid.toRows)
private def box27686_25_gram1266_run32 : Option (Grid 12) := box27686_25_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1266_run32_eq : (box27686_25_gram1266_run0.bind (run row27686Orientation.signs 12 0x807370828072703287a132718721213032103287218782b6)) = box27686_25_gram1266_run32 := by decide +kernel

private theorem box27686_25_gram1266_run : box27686_25_gram1265_left.bind (run row27686Orientation.signs 44 0x807370828072703287a132718721213032103287218782b6b2858673827381738073b253763287a185a16387b58686738573527381732173763287a163703270b3a8638760878173807360727632a3715371703163703270) = box27686_25_gram1266_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x807370828072703287a132718721213032103287218782b6b2858673827381738073b253763287a185a16387b58686738573527381732173763287a163703270b3a8638760878173807360727632a3715371703163703270 box27686_25_gram1266_run0_eq (box27686_25_gram1266_run32_eq)

def box27686_25_gram1266 : Tree 12 := .close 44 0x807370828072703287a132718721213032103287218782b6b2858673827381738073b253763287a185a16387b58686738573527381732173763287a163703270b3a8638760878173807360727632a3715371703163703270
private theorem box27686_25_gram1266_checked : box27686_25_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1266_run (by decide +kernel)

private def box27686_25_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1265_right.bind (run row27686Orientation.signs 32 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a59183857382735273817321738073a653763287a185a184a140818571983184906370327098408640b3a86387608764a5918381738073a65360727632a3715371703163703270))).map Grid.toRows)
private def box27686_25_gram1267_run0 : Option (Grid 12) := box27686_25_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1267_run0_eq : (box27686_25_gram1265_right.bind (run row27686Orientation.signs 32 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a59183857382735273817321738073a653763287a185a184a140818571983184906370327098408640b3a86387608764a5918381738073a65360727632a3715371703163703270)) = box27686_25_gram1267_run0 := by decide +kernel

private def box27686_25_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1267_run0.bind (run row27686Orientation.signs 32 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a5918385738273))).map Grid.toRows)
private def box27686_25_gram1267_run32 : Option (Grid 12) := box27686_25_gram1267_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1267_run32_eq : (box27686_25_gram1267_run0.bind (run row27686Orientation.signs 32 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a5918385738273)) = box27686_25_gram1267_run32 := by decide +kernel

private def box27686_25_gram1267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1267_run32.bind (run row27686Orientation.signs 11 0x6082803282a1a27132712130321086b996b832872187))).map Grid.toRows)
private def box27686_25_gram1267_run64 : Option (Grid 12) := box27686_25_gram1267_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1267_run64_eq : (box27686_25_gram1267_run32.bind (run row27686Orientation.signs 11 0x6082803282a1a27132712130321086b996b832872187)) = box27686_25_gram1267_run64 := by decide +kernel

private theorem box27686_25_gram1267_run : box27686_25_gram1265_right.bind (run row27686Orientation.signs 75 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a59183857382735273817321738073a653763287a185a184a140818571983184906370327098408640b3a86387608764a5918381738073a65360727632a3715371703163703270) = box27686_25_gram1267_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a59183857382735273817321738073a653763287a185a184a140818571983184906370327098408640b3a86387608764a5918381738073a65360727632a3715371703163703270 box27686_25_gram1267_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a5918385738273 box27686_25_gram1267_run32_eq (box27686_25_gram1267_run64_eq))

def box27686_25_gram1267 : Tree 12 := .close 75 0x6082803282a1a27132712130321086b996b83287218798b682b6b285817387a1983121809640864096b8608782b6918381738073b253763287a140819831903184906490864096b863876087b58664a59183857382735273817321738073a653763287a185a184a140818571983184906370327098408640b3a86387608764a5918381738073a65360727632a3715371703163703270
private theorem box27686_25_gram1267_checked : box27686_25_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1265_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1267_run (by decide +kernel)

def box27686_25_gram1265 : Tree 12 := .split 69 0x6387608776326370638760877632637063876087763263706387608776326370638776326387763263706387608776326387765387a16370864063a8608764a5a6537653a6718490637098408640608764a59173817361738073a65376534081849063706087765387a184a140815471537184906370617581738073765387a175a184a1a471a3716370 3 7 (84620895400745) box27686_25_gram1266 box27686_25_gram1267
private theorem box27686_25_gram1265_checked : box27686_25_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1263_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1265_run box27686_25_gram1265_left_eq box27686_25_gram1265_right_eq box27686_25_gram1266_checked box27686_25_gram1267_checked

def box27686_25_gram1263 : Tree 12 := .split 9 0x8473765343903270607287a1437140717031 1 10 (38475957199675) box27686_25_gram1264 box27686_25_gram1265
private theorem box27686_25_gram1263_checked : box27686_25_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1263_run box27686_25_gram1263_left_eq box27686_25_gram1263_right_eq box27686_25_gram1264_checked box27686_25_gram1265_checked

def box27686_25_gram1261 : Tree 12 := .split 9 0x978398308073637287a17653637232707031 1 7 (-38475957199676) box27686_25_gram1262 box27686_25_gram1263
private theorem box27686_25_gram1261_checked : box27686_25_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1253_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1261_run box27686_25_gram1261_left_eq box27686_25_gram1261_right_eq box27686_25_gram1262_checked box27686_25_gram1263_checked

def box27686_25_gram1253 : Tree 12 := .split 1 0x75a1 3 7 (78717578518465) box27686_25_gram1254 box27686_25_gram1261
theorem box27686_25_gram1253_checked : box27686_25_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1253_run box27686_25_gram1253_left_eq box27686_25_gram1253_right_eq box27686_25_gram1254_checked box27686_25_gram1261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
