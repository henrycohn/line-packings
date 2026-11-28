module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram384_left.bind (run row36647Orientation.signs 3 0x85a69276a265))).map Grid.toRows)
private def box36647_12_gram385_run0 : Option (Grid 11) := box36647_12_gram385_run0Rows.map Grid.ofRows
private theorem box36647_12_gram385_run0_eq : (box36647_12_gram384_left.bind (run row36647Orientation.signs 3 0x85a69276a265)) = box36647_12_gram385_run0 := by decide +kernel

private theorem box36647_12_gram385_run : box36647_12_gram384_left.bind (run row36647Orientation.signs 3 0x85a69276a265) = box36647_12_gram385_run0 :=
  box36647_12_gram385_run0_eq

private def box36647_12_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram385_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram385_left : Option (Grid 11) := box36647_12_gram385_leftRows.map Grid.ofRows
private theorem box36647_12_gram385_left_eq : splitChild? row36647Orientation.signs box36647_12_gram385_run0 0 0 4 5 (63107408756382) false = box36647_12_gram385_left := by decide +kernel

private def box36647_12_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram385_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram385_right : Option (Grid 11) := box36647_12_gram385_rightRows.map Grid.ofRows
private theorem box36647_12_gram385_right_eq : splitChild? row36647Orientation.signs box36647_12_gram385_run0 0 0 4 5 (63107408756382) true = box36647_12_gram385_right := by decide +kernel

private def box36647_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram385_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_12_gram386_run0 : Option (Grid 11) := box36647_12_gram386_run0Rows.map Grid.ofRows
private theorem box36647_12_gram386_run0_eq : (box36647_12_gram385_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram386_run0 := by decide +kernel

private theorem box36647_12_gram386_run : box36647_12_gram385_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram386_run0 :=
  box36647_12_gram386_run0_eq

private def box36647_12_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram386_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram386_left : Option (Grid 11) := box36647_12_gram386_leftRows.map Grid.ofRows
private theorem box36647_12_gram386_left_eq : splitChild? row36647Orientation.signs box36647_12_gram386_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram386_left := by decide +kernel

private def box36647_12_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram386_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram386_right : Option (Grid 11) := box36647_12_gram386_rightRows.map Grid.ofRows
private theorem box36647_12_gram386_right_eq : splitChild? row36647Orientation.signs box36647_12_gram386_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram386_right := by decide +kernel

private def box36647_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram386_left.bind (run row36647Orientation.signs 8 0x9072a052506161524251216561949154615221a68694619498649564))).map Grid.toRows)
private def box36647_12_gram387_run0 : Option (Grid 11) := box36647_12_gram387_run0Rows.map Grid.ofRows
private theorem box36647_12_gram387_run0_eq : (box36647_12_gram386_left.bind (run row36647Orientation.signs 8 0x9072a052506161524251216561949154615221a68694619498649564)) = box36647_12_gram387_run0 := by decide +kernel

private def box36647_12_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram387_run0.bind (run row36647Orientation.signs 6 0x9072a0525061615242512165))).map Grid.toRows)
private def box36647_12_gram387_run8 : Option (Grid 11) := box36647_12_gram387_run8Rows.map Grid.ofRows
private theorem box36647_12_gram387_run8_eq : (box36647_12_gram387_run0.bind (run row36647Orientation.signs 6 0x9072a0525061615242512165)) = box36647_12_gram387_run8 := by decide +kernel

private theorem box36647_12_gram387_run : box36647_12_gram386_left.bind (run row36647Orientation.signs 14 0x9072a052506161524251216561949154615221a68694619498649564) = box36647_12_gram387_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9072a052506161524251216561949154615221a68694619498649564 box36647_12_gram387_run0_eq (box36647_12_gram387_run8_eq)

private def box36647_12_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram387_run8 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram387_left : Option (Grid 11) := box36647_12_gram387_leftRows.map Grid.ofRows
private theorem box36647_12_gram387_left_eq : splitChild? row36647Orientation.signs box36647_12_gram387_run8 0 0 5 6 (112815980040712) false = box36647_12_gram387_left := by decide +kernel

private def box36647_12_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram387_run8 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram387_right : Option (Grid 11) := box36647_12_gram387_rightRows.map Grid.ofRows
private theorem box36647_12_gram387_right_eq : splitChild? row36647Orientation.signs box36647_12_gram387_run8 0 0 5 6 (112815980040712) true = box36647_12_gram387_right := by decide +kernel

private def box36647_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram387_left.bind (run row36647Orientation.signs 8 0x6052502185a642a686a42154a45242a6a45242a681a67495a465a2657165956461546152))).map Grid.toRows)
private def box36647_12_gram388_run0 : Option (Grid 11) := box36647_12_gram388_run0Rows.map Grid.ofRows
private theorem box36647_12_gram388_run0_eq : (box36647_12_gram387_left.bind (run row36647Orientation.signs 8 0x6052502185a642a686a42154a45242a6a45242a681a67495a465a2657165956461546152)) = box36647_12_gram388_run0 := by decide +kernel

private def box36647_12_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram388_run0.bind (run row36647Orientation.signs 8 0x6052502185a642a686a42154a45242a6a45242a6))).map Grid.toRows)
private def box36647_12_gram388_run8 : Option (Grid 11) := box36647_12_gram388_run8Rows.map Grid.ofRows
private theorem box36647_12_gram388_run8_eq : (box36647_12_gram388_run0.bind (run row36647Orientation.signs 8 0x6052502185a642a686a42154a45242a6a45242a6)) = box36647_12_gram388_run8 := by decide +kernel

private def box36647_12_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram388_run8.bind (run row36647Orientation.signs 2 0x60525021))).map Grid.toRows)
private def box36647_12_gram388_run16 : Option (Grid 11) := box36647_12_gram388_run16Rows.map Grid.ofRows
private theorem box36647_12_gram388_run16_eq : (box36647_12_gram388_run8.bind (run row36647Orientation.signs 2 0x60525021)) = box36647_12_gram388_run16 := by decide +kernel

private theorem box36647_12_gram388_run : box36647_12_gram387_left.bind (run row36647Orientation.signs 18 0x6052502185a642a686a42154a45242a6a45242a681a67495a465a2657165956461546152) = box36647_12_gram388_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6052502185a642a686a42154a45242a6a45242a681a67495a465a2657165956461546152 box36647_12_gram388_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6052502185a642a686a42154a45242a6a45242a6 box36647_12_gram388_run8_eq (box36647_12_gram388_run16_eq))

private def box36647_12_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram388_run16 0 0 4 5 (56893837345841) false).map Grid.toRows)
private def box36647_12_gram388_left : Option (Grid 11) := box36647_12_gram388_leftRows.map Grid.ofRows
private theorem box36647_12_gram388_left_eq : splitChild? row36647Orientation.signs box36647_12_gram388_run16 0 0 4 5 (56893837345841) false = box36647_12_gram388_left := by decide +kernel

private def box36647_12_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram388_run16 0 0 4 5 (56893837345841) true).map Grid.toRows)
private def box36647_12_gram388_right : Option (Grid 11) := box36647_12_gram388_rightRows.map Grid.ofRows
private theorem box36647_12_gram388_right_eq : splitChild? row36647Orientation.signs box36647_12_gram388_run16 0 0 4 5 (56893837345841) true = box36647_12_gram388_right := by decide +kernel

private def box36647_12_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram388_left.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a165956486548254725481546154215442514051))).map Grid.toRows)
private def box36647_12_gram389_run0 : Option (Grid 11) := box36647_12_gram389_run0Rows.map Grid.ofRows
private theorem box36647_12_gram389_run0_eq : (box36647_12_gram388_left.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a165956486548254725481546154215442514051)) = box36647_12_gram389_run0 := by decide +kernel

private def box36647_12_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram389_run0.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a1659564))).map Grid.toRows)
private def box36647_12_gram389_run8 : Option (Grid 11) := box36647_12_gram389_run8Rows.map Grid.ofRows
private theorem box36647_12_gram389_run8_eq : (box36647_12_gram389_run0.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a1659564)) = box36647_12_gram389_run8 := by decide +kernel

private def box36647_12_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram389_run8.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041))).map Grid.toRows)
private def box36647_12_gram389_run16 : Option (Grid 11) := box36647_12_gram389_run16Rows.map Grid.ofRows
private theorem box36647_12_gram389_run16_eq : (box36647_12_gram389_run8.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041)) = box36647_12_gram389_run16 := by decide +kernel

private def box36647_12_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram389_run16.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a9617061745180417120765472549154))).map Grid.toRows)
private def box36647_12_gram389_run24 : Option (Grid 11) := box36647_12_gram389_run24Rows.map Grid.ofRows
private theorem box36647_12_gram389_run24_eq : (box36647_12_gram389_run16.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791a9617061745180417120765472549154)) = box36647_12_gram389_run24 := by decide +kernel

private def box36647_12_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram389_run24.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791))).map Grid.toRows)
private def box36647_12_gram389_run32 : Option (Grid 11) := box36647_12_gram389_run32Rows.map Grid.ofRows
private theorem box36647_12_gram389_run32_eq : (box36647_12_gram389_run24.bind (run row36647Orientation.signs 8 0x946595747451712072a570838742a791)) = box36647_12_gram389_run32 := by decide +kernel

private theorem box36647_12_gram389_run : box36647_12_gram388_left.bind (run row36647Orientation.signs 40 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a165956486548254725481546154215442514051) = box36647_12_gram389_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a165956486548254725481546154215442514051 box36647_12_gram389_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a1659564 box36647_12_gram389_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041 box36647_12_gram389_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x946595747451712072a570838742a791a9617061745180417120765472549154 box36647_12_gram389_run24_eq (box36647_12_gram389_run32_eq))))

def box36647_12_gram389 : Tree 11 := .close 40 0x946595747451712072a570838742a791a961706174518041712076547254915481547154708360528742506140518041502185a682a642a67495a465a165956486548254725481546154215442514051
private theorem box36647_12_gram389_checked : box36647_12_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram388_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram389_run (by decide +kernel)

private def box36647_12_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram388_right.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564825472549154715461542154a4524251))).map Grid.toRows)
private def box36647_12_gram390_run0 : Option (Grid 11) := box36647_12_gram390_run0Rows.map Grid.ofRows
private theorem box36647_12_gram390_run0_eq : (box36647_12_gram388_right.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564825472549154715461542154a4524251)) = box36647_12_gram390_run0 := by decide +kernel

private def box36647_12_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram390_run0.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564))).map Grid.toRows)
private def box36647_12_gram390_run8 : Option (Grid 11) := box36647_12_gram390_run8Rows.map Grid.ofRows
private theorem box36647_12_gram390_run8_eq : (box36647_12_gram390_run0.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564)) = box36647_12_gram390_run8 := by decide +kernel

private def box36647_12_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram390_run8.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051))).map Grid.toRows)
private def box36647_12_gram390_run16 : Option (Grid 11) := box36647_12_gram390_run16Rows.map Grid.ofRows
private theorem box36647_12_gram390_run16_eq : (box36647_12_gram390_run8.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051)) = box36647_12_gram390_run16 := by decide +kernel

private def box36647_12_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram390_run16.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154))).map Grid.toRows)
private def box36647_12_gram390_run24 : Option (Grid 11) := box36647_12_gram390_run24Rows.map Grid.ofRows
private theorem box36647_12_gram390_run24_eq : (box36647_12_gram390_run16.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154)) = box36647_12_gram390_run24 := by decide +kernel

private def box36647_12_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram390_run24.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061))).map Grid.toRows)
private def box36647_12_gram390_run32 : Option (Grid 11) := box36647_12_gram390_run32Rows.map Grid.ofRows
private theorem box36647_12_gram390_run32_eq : (box36647_12_gram390_run24.bind (run row36647Orientation.signs 8 0x946595747451712072a5215470838742a791a9617061)) = box36647_12_gram390_run32 := by decide +kernel

private def box36647_12_gram390_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram390_run32.bind (run row36647Orientation.signs 3 0x946595747451))).map Grid.toRows)
private def box36647_12_gram390_run40 : Option (Grid 11) := box36647_12_gram390_run40Rows.map Grid.ofRows
private theorem box36647_12_gram390_run40_eq : (box36647_12_gram390_run32.bind (run row36647Orientation.signs 3 0x946595747451)) = box36647_12_gram390_run40 := by decide +kernel

private theorem box36647_12_gram390_run : box36647_12_gram388_right.bind (run row36647Orientation.signs 43 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564825472549154715461542154a4524251) = box36647_12_gram390_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564825472549154715461542154a4524251 box36647_12_gram390_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564 box36647_12_gram390_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051 box36647_12_gram390_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154 box36647_12_gram390_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x946595747451712072a5215470838742a791a9617061 box36647_12_gram390_run32_eq (box36647_12_gram390_run40_eq)))))

def box36647_12_gram390 : Tree 11 := .close 43 0x946595747451712072a5215470838742a791a9617061804181a982a642a672a5985491547154a4526052a7427691a961506176514051502185a642a67495a465a16586a49564825472549154715461542154a4524251
private theorem box36647_12_gram390_checked : box36647_12_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram388_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram390_run (by decide +kernel)

def box36647_12_gram388 : Tree 11 := .split 18 0x6052502185a642a686a42154a45242a6a45242a681a67495a465a2657165956461546152 4 5 (56893837345841) box36647_12_gram389 box36647_12_gram390
private theorem box36647_12_gram388_checked : box36647_12_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram387_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram388_run box36647_12_gram388_left_eq box36647_12_gram388_right_eq box36647_12_gram389_checked box36647_12_gram390_checked

private def box36647_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram387_right.bind (run row36647Orientation.signs 6 0x31209154215442a6a4659564))).map Grid.toRows)
private def box36647_12_gram391_run0 : Option (Grid 11) := box36647_12_gram391_run0Rows.map Grid.ofRows
private theorem box36647_12_gram391_run0_eq : (box36647_12_gram387_right.bind (run row36647Orientation.signs 6 0x31209154215442a6a4659564)) = box36647_12_gram391_run0 := by decide +kernel

private theorem box36647_12_gram391_run : box36647_12_gram387_right.bind (run row36647Orientation.signs 6 0x31209154215442a6a4659564) = box36647_12_gram391_run0 :=
  box36647_12_gram391_run0_eq

private def box36647_12_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram391_run0 0 0 5 6 (119029551451253) false).map Grid.toRows)
private def box36647_12_gram391_left : Option (Grid 11) := box36647_12_gram391_leftRows.map Grid.ofRows
private theorem box36647_12_gram391_left_eq : splitChild? row36647Orientation.signs box36647_12_gram391_run0 0 0 5 6 (119029551451253) false = box36647_12_gram391_left := by decide +kernel

private def box36647_12_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram391_run0 0 0 5 6 (119029551451253) true).map Grid.toRows)
private def box36647_12_gram391_right : Option (Grid 11) := box36647_12_gram391_rightRows.map Grid.ofRows
private theorem box36647_12_gram391_right_eq : splitChild? row36647Orientation.signs box36647_12_gram391_run0 0 0 5 6 (119029551451253) true = box36647_12_gram391_right := by decide +kernel

private def box36647_12_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram391_left.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a4657465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_12_gram392_run0 : Option (Grid 11) := box36647_12_gram392_run0Rows.map Grid.ofRows
private theorem box36647_12_gram392_run0_eq : (box36647_12_gram391_left.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a4657465a265a16571652165956461546152)) = box36647_12_gram392_run0 := by decide +kernel

private def box36647_12_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram392_run0.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a465))).map Grid.toRows)
private def box36647_12_gram392_run8 : Option (Grid 11) := box36647_12_gram392_run8Rows.map Grid.ofRows
private theorem box36647_12_gram392_run8_eq : (box36647_12_gram392_run0.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a465)) = box36647_12_gram392_run8 := by decide +kernel

private def box36647_12_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram392_run8.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a998549154))).map Grid.toRows)
private def box36647_12_gram392_run16 : Option (Grid 11) := box36647_12_gram392_run16Rows.map Grid.ofRows
private theorem box36647_12_gram392_run16_eq : (box36647_12_gram392_run8.bind (run row36647Orientation.signs 8 0x85a642a672a586a4a79150618041821081a998549154)) = box36647_12_gram392_run16 := by decide +kernel

private def box36647_12_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram392_run16.bind (run row36647Orientation.signs 3 0x85a642a672a5))).map Grid.toRows)
private def box36647_12_gram392_run24 : Option (Grid 11) := box36647_12_gram392_run24Rows.map Grid.ofRows
private theorem box36647_12_gram392_run24_eq : (box36647_12_gram392_run16.bind (run row36647Orientation.signs 3 0x85a642a672a5)) = box36647_12_gram392_run24 := by decide +kernel

private theorem box36647_12_gram392_run : box36647_12_gram391_left.bind (run row36647Orientation.signs 27 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a4657465a265a16571652165956461546152) = box36647_12_gram392_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a4657465a265a16571652165956461546152 box36647_12_gram392_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a465 box36647_12_gram392_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x85a642a672a586a4a79150618041821081a998549154 box36647_12_gram392_run16_eq (box36647_12_gram392_run24_eq)))

private def box36647_12_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram392_run24 0 0 4 5 (56893837345841) false).map Grid.toRows)
private def box36647_12_gram392_left : Option (Grid 11) := box36647_12_gram392_leftRows.map Grid.ofRows
private theorem box36647_12_gram392_left_eq : splitChild? row36647Orientation.signs box36647_12_gram392_run24 0 0 4 5 (56893837345841) false = box36647_12_gram392_left := by decide +kernel

private def box36647_12_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram392_run24 0 0 4 5 (56893837345841) true).map Grid.toRows)
private def box36647_12_gram392_right : Option (Grid 11) := box36647_12_gram392_rightRows.map Grid.ofRows
private theorem box36647_12_gram392_right_eq : splitChild? row36647Orientation.signs box36647_12_gram392_run24 0 0 4 5 (56893837345841) true = box36647_12_gram392_right := by decide +kernel

private def box36647_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram392_left.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165a0849564985491546154a45242514051))).map Grid.toRows)
private def box36647_12_gram393_run0 : Option (Grid 11) := box36647_12_gram393_run0Rows.map Grid.ofRows
private theorem box36647_12_gram393_run0_eq : (box36647_12_gram392_left.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165a0849564985491546154a45242514051)) = box36647_12_gram393_run0 := by decide +kernel

private def box36647_12_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run0.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165))).map Grid.toRows)
private def box36647_12_gram393_run8 : Option (Grid 11) := box36647_12_gram393_run8Rows.map Grid.ofRows
private theorem box36647_12_gram393_run8_eq : (box36647_12_gram393_run0.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165)) = box36647_12_gram393_run8 := by decide +kernel

private def box36647_12_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run8.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a9))).map Grid.toRows)
private def box36647_12_gram393_run16 : Option (Grid 11) := box36647_12_gram393_run16Rows.map Grid.ofRows
private theorem box36647_12_gram393_run16_eq : (box36647_12_gram393_run8.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a9)) = box36647_12_gram393_run16 := by decide +kernel

private def box36647_12_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run16.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a342))).map Grid.toRows)
private def box36647_12_gram393_run24 : Option (Grid 11) := box36647_12_gram393_run24Rows.map Grid.ofRows
private theorem box36647_12_gram393_run24_eq : (box36647_12_gram393_run16.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a342)) = box36647_12_gram393_run24 := by decide +kernel

private def box36647_12_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run24.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254))).map Grid.toRows)
private def box36647_12_gram393_run32 : Option (Grid 11) := box36647_12_gram393_run32Rows.map Grid.ofRows
private theorem box36647_12_gram393_run32_eq : (box36647_12_gram393_run24.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254)) = box36647_12_gram393_run32 := by decide +kernel

private def box36647_12_gram393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run32.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a9))).map Grid.toRows)
private def box36647_12_gram393_run40 : Option (Grid 11) := box36647_12_gram393_run40Rows.map Grid.ofRows
private theorem box36647_12_gram393_run40_eq : (box36647_12_gram393_run32.bind (run row36647Orientation.signs 8 0x70437082437280724072873270617651745182703270873087207120821082a980a9)) = box36647_12_gram393_run40 := by decide +kernel

private def box36647_12_gram393_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run40.bind (run row36647Orientation.signs 8 0x704370824372807240728732706176517451))).map Grid.toRows)
private def box36647_12_gram393_run48 : Option (Grid 11) := box36647_12_gram393_run48Rows.map Grid.ofRows
private theorem box36647_12_gram393_run48_eq : (box36647_12_gram393_run40.bind (run row36647Orientation.signs 8 0x704370824372807240728732706176517451)) = box36647_12_gram393_run48 := by decide +kernel

private def box36647_12_gram393_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram393_run48.bind (run row36647Orientation.signs 1 0x7043))).map Grid.toRows)
private def box36647_12_gram393_run56 : Option (Grid 11) := box36647_12_gram393_run56Rows.map Grid.ofRows
private theorem box36647_12_gram393_run56_eq : (box36647_12_gram393_run48.bind (run row36647Orientation.signs 1 0x7043)) = box36647_12_gram393_run56 := by decide +kernel

private theorem box36647_12_gram393_run : box36647_12_gram392_left.bind (run row36647Orientation.signs 57 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165a0849564985491546154a45242514051) = box36647_12_gram393_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165a0849564985491546154a45242514051 box36647_12_gram393_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165 box36647_12_gram393_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a9 box36647_12_gram393_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a342 box36647_12_gram393_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254 box36647_12_gram393_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x70437082437280724072873270617651745182703270873087207120821082a980a9 box36647_12_gram393_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x704370824372807240728732706176517451 box36647_12_gram393_run48_eq (box36647_12_gram393_run56_eq)))))))

def box36647_12_gram393 : Tree 11 := .close 57 0x70437082437280724072873270617651745182703270873087207120821082a980a943a890a842a672a5a084985487549254715470547083a4526052a7428742a34290a1a96140518041a0215021821085a982a981a943a842a67495a465a1652165a0849564985491546154a45242514051
private theorem box36647_12_gram393_checked : box36647_12_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram392_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram393_run (by decide +kernel)

private def box36647_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram392_right.bind (run row36647Orientation.signs 8 0x742040a842a672a57083a742874240518041a021821082a981a97495a465a1652165956491546154))).map Grid.toRows)
private def box36647_12_gram394_run0 : Option (Grid 11) := box36647_12_gram394_run0Rows.map Grid.ofRows
private theorem box36647_12_gram394_run0_eq : (box36647_12_gram392_right.bind (run row36647Orientation.signs 8 0x742040a842a672a57083a742874240518041a021821082a981a97495a465a1652165956491546154)) = box36647_12_gram394_run0 := by decide +kernel

private def box36647_12_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram394_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a57083a742874240518041a021821082a9))).map Grid.toRows)
private def box36647_12_gram394_run8 : Option (Grid 11) := box36647_12_gram394_run8Rows.map Grid.ofRows
private theorem box36647_12_gram394_run8_eq : (box36647_12_gram394_run0.bind (run row36647Orientation.signs 8 0x742040a842a672a57083a742874240518041a021821082a9)) = box36647_12_gram394_run8 := by decide +kernel

private def box36647_12_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram394_run8.bind (run row36647Orientation.signs 4 0x742040a842a672a5))).map Grid.toRows)
private def box36647_12_gram394_run16 : Option (Grid 11) := box36647_12_gram394_run16Rows.map Grid.ofRows
private theorem box36647_12_gram394_run16_eq : (box36647_12_gram394_run8.bind (run row36647Orientation.signs 4 0x742040a842a672a5)) = box36647_12_gram394_run16 := by decide +kernel

private theorem box36647_12_gram394_run : box36647_12_gram392_right.bind (run row36647Orientation.signs 20 0x742040a842a672a57083a742874240518041a021821082a981a97495a465a1652165956491546154) = box36647_12_gram394_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x742040a842a672a57083a742874240518041a021821082a981a97495a465a1652165956491546154 box36647_12_gram394_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a842a672a57083a742874240518041a021821082a9 box36647_12_gram394_run8_eq (box36647_12_gram394_run16_eq))

def box36647_12_gram394 : Tree 11 := .close 20 0x742040a842a672a57083a742874240518041a021821082a981a97495a465a1652165956491546154
private theorem box36647_12_gram394_checked : box36647_12_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram394_run (by decide +kernel)

def box36647_12_gram392 : Tree 11 := .split 27 0x85a642a672a586a4a79150618041821081a99854915471546052a9614051502185a67495a4657465a265a16571652165956461546152 4 5 (56893837345841) box36647_12_gram393 box36647_12_gram394
private theorem box36647_12_gram392_checked : box36647_12_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram392_run box36647_12_gram392_left_eq box36647_12_gram392_right_eq box36647_12_gram393_checked box36647_12_gram394_checked

private def box36647_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram391_right.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6a465a265a16521659564635461546152))).map Grid.toRows)
private def box36647_12_gram395_run0 : Option (Grid 11) := box36647_12_gram395_run0Rows.map Grid.ofRows
private theorem box36647_12_gram395_run0_eq : (box36647_12_gram391_right.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6a465a265a16521659564635461546152)) = box36647_12_gram395_run0 := by decide +kernel

private def box36647_12_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram395_run0.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6))).map Grid.toRows)
private def box36647_12_gram395_run8 : Option (Grid 11) := box36647_12_gram395_run8Rows.map Grid.ofRows
private theorem box36647_12_gram395_run8_eq : (box36647_12_gram395_run0.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6)) = box36647_12_gram395_run8 := by decide +kernel

private def box36647_12_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram395_run8.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8))).map Grid.toRows)
private def box36647_12_gram395_run16 : Option (Grid 11) := box36647_12_gram395_run16Rows.map Grid.ofRows
private theorem box36647_12_gram395_run16_eq : (box36647_12_gram395_run8.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8)) = box36647_12_gram395_run16 := by decide +kernel

private def box36647_12_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram395_run16.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a89854))).map Grid.toRows)
private def box36647_12_gram395_run24 : Option (Grid 11) := box36647_12_gram395_run24Rows.map Grid.ofRows
private theorem box36647_12_gram395_run24_eq : (box36647_12_gram395_run16.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a89854)) = box36647_12_gram395_run24 := by decide +kernel

private def box36647_12_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram395_run24.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a061))).map Grid.toRows)
private def box36647_12_gram395_run32 : Option (Grid 11) := box36647_12_gram395_run32Rows.map Grid.ofRows
private theorem box36647_12_gram395_run32_eq : (box36647_12_gram395_run24.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a061)) = box36647_12_gram395_run32 := by decide +kernel

private def box36647_12_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram395_run32.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0))).map Grid.toRows)
private def box36647_12_gram395_run40 : Option (Grid 11) := box36647_12_gram395_run40Rows.map Grid.ofRows
private theorem box36647_12_gram395_run40_eq : (box36647_12_gram395_run32.bind (run row36647Orientation.signs 8 0x108480534053504353424051502121a0)) = box36647_12_gram395_run40 := by decide +kernel

private theorem box36647_12_gram395_run : box36647_12_gram391_right.bind (run row36647Orientation.signs 48 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6a465a265a16521659564635461546152) = box36647_12_gram395_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6a465a265a16521659564635461546152 box36647_12_gram395_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6 box36647_12_gram395_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8 box36647_12_gram395_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a89854 box36647_12_gram395_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x108480534053504353424051502121a0321081a943a853979854a083a342a061 box36647_12_gram395_run32_eq (box36647_12_gram395_run40_eq)))))

def box36647_12_gram395 : Tree 11 := .close 48 0x108480534053504353424051502121a0321081a943a853979854a083a342a0618041316085a981a993a863a843a8985486546052a342a9615061405185a943a8985491546052a961a361502185a642a6a465a265a16521659564635461546152
private theorem box36647_12_gram395_checked : box36647_12_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram391_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram395_run (by decide +kernel)

def box36647_12_gram391 : Tree 11 := .split 6 0x31209154215442a6a4659564 5 6 (119029551451253) box36647_12_gram392 box36647_12_gram395
private theorem box36647_12_gram391_checked : box36647_12_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram387_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram391_run box36647_12_gram391_left_eq box36647_12_gram391_right_eq box36647_12_gram392_checked box36647_12_gram395_checked

def box36647_12_gram387 : Tree 11 := .split 14 0x9072a052506161524251216561949154615221a68694619498649564 5 6 (112815980040712) box36647_12_gram388 box36647_12_gram391
private theorem box36647_12_gram387_checked : box36647_12_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram387_run box36647_12_gram387_left_eq box36647_12_gram387_right_eq box36647_12_gram388_checked box36647_12_gram391_checked

private def box36647_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram386_right.bind (run row36647Orientation.signs 8 0xa452a051502142a62154a452425142a621a6a4656194))).map Grid.toRows)
private def box36647_12_gram396_run0 : Option (Grid 11) := box36647_12_gram396_run0Rows.map Grid.ofRows
private theorem box36647_12_gram396_run0_eq : (box36647_12_gram386_right.bind (run row36647Orientation.signs 8 0xa452a051502142a62154a452425142a621a6a4656194)) = box36647_12_gram396_run0 := by decide +kernel

private def box36647_12_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram396_run0.bind (run row36647Orientation.signs 3 0xa452a0515021))).map Grid.toRows)
private def box36647_12_gram396_run8 : Option (Grid 11) := box36647_12_gram396_run8Rows.map Grid.ofRows
private theorem box36647_12_gram396_run8_eq : (box36647_12_gram396_run0.bind (run row36647Orientation.signs 3 0xa452a0515021)) = box36647_12_gram396_run8 := by decide +kernel

private theorem box36647_12_gram396_run : box36647_12_gram386_right.bind (run row36647Orientation.signs 11 0xa452a051502142a62154a452425142a621a6a4656194) = box36647_12_gram396_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa452a051502142a62154a452425142a621a6a4656194 box36647_12_gram396_run0_eq (box36647_12_gram396_run8_eq)

private def box36647_12_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram396_run8 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram396_left : Option (Grid 11) := box36647_12_gram396_leftRows.map Grid.ofRows
private theorem box36647_12_gram396_left_eq : splitChild? row36647Orientation.signs box36647_12_gram396_run8 0 0 5 6 (112815980040712) false = box36647_12_gram396_left := by decide +kernel

private def box36647_12_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram396_run8 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram396_right : Option (Grid 11) := box36647_12_gram396_rightRows.map Grid.ofRows
private theorem box36647_12_gram396_right_eq : splitChild? row36647Orientation.signs box36647_12_gram396_run8 0 0 5 6 (112815980040712) true = box36647_12_gram396_right := by decide +kernel

private def box36647_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram396_left.bind (run row36647Orientation.signs 8 0x524142a6a465a265a4526452654142a6a465a26561546152))).map Grid.toRows)
private def box36647_12_gram397_run0 : Option (Grid 11) := box36647_12_gram397_run0Rows.map Grid.ofRows
private theorem box36647_12_gram397_run0_eq : (box36647_12_gram396_left.bind (run row36647Orientation.signs 8 0x524142a6a465a265a4526452654142a6a465a26561546152)) = box36647_12_gram397_run0 := by decide +kernel

private def box36647_12_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram397_run0.bind (run row36647Orientation.signs 4 0x524142a6a465a265))).map Grid.toRows)
private def box36647_12_gram397_run8 : Option (Grid 11) := box36647_12_gram397_run8Rows.map Grid.ofRows
private theorem box36647_12_gram397_run8_eq : (box36647_12_gram397_run0.bind (run row36647Orientation.signs 4 0x524142a6a465a265)) = box36647_12_gram397_run8 := by decide +kernel

private theorem box36647_12_gram397_run : box36647_12_gram396_left.bind (run row36647Orientation.signs 12 0x524142a6a465a265a4526452654142a6a465a26561546152) = box36647_12_gram397_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x524142a6a465a265a4526452654142a6a465a26561546152 box36647_12_gram397_run0_eq (box36647_12_gram397_run8_eq)

def box36647_12_gram397 : Tree 11 := .close 12 0x524142a6a465a265a4526452654142a6a465a26561546152
private theorem box36647_12_gram397_checked : box36647_12_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram396_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram397_run (by decide +kernel)

private def box36647_12_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram396_right.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_12_gram398_run0 : Option (Grid 11) := box36647_12_gram398_run0Rows.map Grid.ofRows
private theorem box36647_12_gram398_run0_eq : (box36647_12_gram396_right.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495a465a265a16571652165956461546152)) = box36647_12_gram398_run0 := by decide +kernel

private def box36647_12_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run0.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495))).map Grid.toRows)
private def box36647_12_gram398_run8 : Option (Grid 11) := box36647_12_gram398_run8Rows.map Grid.ofRows
private theorem box36647_12_gram398_run8_eq : (box36647_12_gram398_run0.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495)) = box36647_12_gram398_run8 := by decide +kernel

private def box36647_12_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run8.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154))).map Grid.toRows)
private def box36647_12_gram398_run16 : Option (Grid 11) := box36647_12_gram398_run16Rows.map Grid.ofRows
private theorem box36647_12_gram398_run16_eq : (box36647_12_gram398_run8.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154)) = box36647_12_gram398_run16 := by decide +kernel

private def box36647_12_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run16.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a96154615061))).map Grid.toRows)
private def box36647_12_gram398_run24 : Option (Grid 11) := box36647_12_gram398_run24Rows.map Grid.ofRows
private theorem box36647_12_gram398_run24_eq : (box36647_12_gram398_run16.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a96154615061)) = box36647_12_gram398_run24 := by decide +kernel

private def box36647_12_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run24.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a4986495648254725471546154))).map Grid.toRows)
private def box36647_12_gram398_run32 : Option (Grid 11) := box36647_12_gram398_run32Rows.map Grid.ofRows
private theorem box36647_12_gram398_run32_eq : (box36647_12_gram398_run24.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a4986495648254725471546154)) = box36647_12_gram398_run32 := by decide +kernel

private def box36647_12_gram398_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run32.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6))).map Grid.toRows)
private def box36647_12_gram398_run40 : Option (Grid 11) := box36647_12_gram398_run40Rows.map Grid.ofRows
private theorem box36647_12_gram398_run40_eq : (box36647_12_gram398_run32.bind (run row36647Orientation.signs 8 0x40a8806586a48073a4528742546170614051a021502185a942a6)) = box36647_12_gram398_run40 := by decide +kernel

private def box36647_12_gram398_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram398_run40.bind (run row36647Orientation.signs 5 0x40a8806586a48073a452))).map Grid.toRows)
private def box36647_12_gram398_run48 : Option (Grid 11) := box36647_12_gram398_run48Rows.map Grid.ofRows
private theorem box36647_12_gram398_run48_eq : (box36647_12_gram398_run40.bind (run row36647Orientation.signs 5 0x40a8806586a48073a452)) = box36647_12_gram398_run48 := by decide +kernel

private theorem box36647_12_gram398_run : box36647_12_gram396_right.bind (run row36647Orientation.signs 53 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495a465a265a16571652165956461546152) = box36647_12_gram398_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495a465a265a16571652165956461546152 box36647_12_gram398_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495 box36647_12_gram398_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154 box36647_12_gram398_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a96154615061 box36647_12_gram398_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a4986495648254725471546154 box36647_12_gram398_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8806586a48073a4528742546170614051a021502185a942a6 box36647_12_gram398_run40_eq (box36647_12_gram398_run48_eq))))))

def box36647_12_gram398 : Tree 11 := .close 53 0x40a8806586a48073a4528742546170614051a021502185a942a6749582a49864956482547254715461542154a452645260527691a961546150617651425142a674959564915471546154a452645260525461502182a642a67495a465a265a16571652165956461546152
private theorem box36647_12_gram398_checked : box36647_12_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram396_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram398_run (by decide +kernel)

def box36647_12_gram396 : Tree 11 := .split 11 0xa452a051502142a62154a452425142a621a6a4656194 5 6 (112815980040712) box36647_12_gram397 box36647_12_gram398
private theorem box36647_12_gram396_checked : box36647_12_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram386_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram396_run box36647_12_gram396_left_eq box36647_12_gram396_right_eq box36647_12_gram397_checked box36647_12_gram398_checked

def box36647_12_gram386 : Tree 11 := .split 2 0x91549564 4 6 (-187378836967209) box36647_12_gram387 box36647_12_gram396
private theorem box36647_12_gram386_checked : box36647_12_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram385_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram386_run box36647_12_gram386_left_eq box36647_12_gram386_right_eq box36647_12_gram387_checked box36647_12_gram396_checked

private def box36647_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram385_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_12_gram399_run0 : Option (Grid 11) := box36647_12_gram399_run0Rows.map Grid.ofRows
private theorem box36647_12_gram399_run0_eq : (box36647_12_gram385_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram399_run0 := by decide +kernel

private theorem box36647_12_gram399_run : box36647_12_gram385_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram399_run0 :=
  box36647_12_gram399_run0_eq

private def box36647_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram399_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram399_left : Option (Grid 11) := box36647_12_gram399_leftRows.map Grid.ofRows
private theorem box36647_12_gram399_left_eq : splitChild? row36647Orientation.signs box36647_12_gram399_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram399_left := by decide +kernel

private def box36647_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram399_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram399_right : Option (Grid 11) := box36647_12_gram399_rightRows.map Grid.ofRows
private theorem box36647_12_gram399_right_eq : splitChild? row36647Orientation.signs box36647_12_gram399_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram399_right := by decide +kernel

private def box36647_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram399_left.bind (run row36647Orientation.signs 8 0x2154425142a621a661949154a496869498649564))).map Grid.toRows)
private def box36647_12_gram400_run0 : Option (Grid 11) := box36647_12_gram400_run0Rows.map Grid.ofRows
private theorem box36647_12_gram400_run0_eq : (box36647_12_gram399_left.bind (run row36647Orientation.signs 8 0x2154425142a621a661949154a496869498649564)) = box36647_12_gram400_run0 := by decide +kernel

private def box36647_12_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram400_run0.bind (run row36647Orientation.signs 2 0x21544251))).map Grid.toRows)
private def box36647_12_gram400_run8 : Option (Grid 11) := box36647_12_gram400_run8Rows.map Grid.ofRows
private theorem box36647_12_gram400_run8_eq : (box36647_12_gram400_run0.bind (run row36647Orientation.signs 2 0x21544251)) = box36647_12_gram400_run8 := by decide +kernel

private theorem box36647_12_gram400_run : box36647_12_gram399_left.bind (run row36647Orientation.signs 10 0x2154425142a621a661949154a496869498649564) = box36647_12_gram400_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2154425142a621a661949154a496869498649564 box36647_12_gram400_run0_eq (box36647_12_gram400_run8_eq)

private def box36647_12_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram400_run8 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram400_left : Option (Grid 11) := box36647_12_gram400_leftRows.map Grid.ofRows
private theorem box36647_12_gram400_left_eq : splitChild? row36647Orientation.signs box36647_12_gram400_run8 0 0 5 6 (112815980040712) false = box36647_12_gram400_left := by decide +kernel

private def box36647_12_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram400_run8 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram400_right : Option (Grid 11) := box36647_12_gram400_rightRows.map Grid.ofRows
private theorem box36647_12_gram400_right_eq : splitChild? row36647Orientation.signs box36647_12_gram400_run8 0 0 5 6 (112815980040712) true = box36647_12_gram400_right := by decide +kernel

private def box36647_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram400_left.bind (run row36647Orientation.signs 8 0x82a998646052a961502182a642a6a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_12_gram401_run0 : Option (Grid 11) := box36647_12_gram401_run0Rows.map Grid.ofRows
private theorem box36647_12_gram401_run0_eq : (box36647_12_gram400_left.bind (run row36647Orientation.signs 8 0x82a998646052a961502182a642a6a465a265a16571652165956461546152)) = box36647_12_gram401_run0 := by decide +kernel

private def box36647_12_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram401_run0.bind (run row36647Orientation.signs 7 0x82a998646052a961502182a642a6))).map Grid.toRows)
private def box36647_12_gram401_run8 : Option (Grid 11) := box36647_12_gram401_run8Rows.map Grid.ofRows
private theorem box36647_12_gram401_run8_eq : (box36647_12_gram401_run0.bind (run row36647Orientation.signs 7 0x82a998646052a961502182a642a6)) = box36647_12_gram401_run8 := by decide +kernel

private theorem box36647_12_gram401_run : box36647_12_gram400_left.bind (run row36647Orientation.signs 15 0x82a998646052a961502182a642a6a465a265a16571652165956461546152) = box36647_12_gram401_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x82a998646052a961502182a642a6a465a265a16571652165956461546152 box36647_12_gram401_run0_eq (box36647_12_gram401_run8_eq)

private def box36647_12_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram401_run8 0 0 4 5 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram401_left : Option (Grid 11) := box36647_12_gram401_leftRows.map Grid.ofRows
private theorem box36647_12_gram401_left_eq : splitChild? row36647Orientation.signs box36647_12_gram401_run8 0 0 4 5 (69320980166923) false = box36647_12_gram401_left := by decide +kernel

private def box36647_12_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram401_run8 0 0 4 5 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram401_right : Option (Grid 11) := box36647_12_gram401_rightRows.map Grid.ofRows
private theorem box36647_12_gram401_right_eq : splitChild? row36647Orientation.signs box36647_12_gram401_run8 0 0 4 5 (69320980166923) true = box36647_12_gram401_right := by decide +kernel

private def box36647_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram401_left.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195a465a165956482549154615421544251))).map Grid.toRows)
private def box36647_12_gram402_run0 : Option (Grid 11) := box36647_12_gram402_run0Rows.map Grid.ofRows
private theorem box36647_12_gram402_run0_eq : (box36647_12_gram401_left.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195a465a165956482549154615421544251)) = box36647_12_gram402_run0 := by decide +kernel

private def box36647_12_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run0.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195))).map Grid.toRows)
private def box36647_12_gram402_run8 : Option (Grid 11) := box36647_12_gram402_run8Rows.map Grid.ofRows
private theorem box36647_12_gram402_run8_eq : (box36647_12_gram402_run0.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195)) = box36647_12_gram402_run8 := by decide +kernel

private def box36647_12_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run8.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961))).map Grid.toRows)
private def box36647_12_gram402_run16 : Option (Grid 11) := box36647_12_gram402_run16Rows.map Grid.ofRows
private theorem box36647_12_gram402_run16_eq : (box36647_12_gram402_run8.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961)) = box36647_12_gram402_run16 := by decide +kernel

private def box36647_12_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run16.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4))).map Grid.toRows)
private def box36647_12_gram402_run24 : Option (Grid 11) := box36647_12_gram402_run24Rows.map Grid.ofRows
private theorem box36647_12_gram402_run24_eq : (box36647_12_gram402_run16.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4)) = box36647_12_gram402_run24 := by decide +kernel

private def box36647_12_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run24.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691))).map Grid.toRows)
private def box36647_12_gram402_run32 : Option (Grid 11) := box36647_12_gram402_run32Rows.map Grid.ofRows
private theorem box36647_12_gram402_run32_eq : (box36647_12_gram402_run24.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691)) = box36647_12_gram402_run32 := by decide +kernel

private def box36647_12_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run32.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9))).map Grid.toRows)
private def box36647_12_gram402_run40 : Option (Grid 11) := box36647_12_gram402_run40Rows.map Grid.ofRows
private theorem box36647_12_gram402_run40_eq : (box36647_12_gram402_run32.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9)) = box36647_12_gram402_run40 := by decide +kernel

private def box36647_12_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run40.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a765769495747083))).map Grid.toRows)
private def box36647_12_gram402_run48 : Option (Grid 11) := box36647_12_gram402_run48Rows.map Grid.ofRows
private theorem box36647_12_gram402_run48_eq : (box36647_12_gram402_run40.bind (run row36647Orientation.signs 8 0x874287328270327072a57495a765769495747083)) = box36647_12_gram402_run48 := by decide +kernel

private def box36647_12_gram402_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram402_run48.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_12_gram402_run56 : Option (Grid 11) := box36647_12_gram402_run56Rows.map Grid.ofRows
private theorem box36647_12_gram402_run56_eq : (box36647_12_gram402_run48.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_12_gram402_run56 := by decide +kernel

private theorem box36647_12_gram402_run : box36647_12_gram401_left.bind (run row36647Orientation.signs 58 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195a465a165956482549154615421544251) = box36647_12_gram402_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195a465a165956482549154615421544251 box36647_12_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195 box36647_12_gram402_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961 box36647_12_gram402_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4 box36647_12_gram402_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691 box36647_12_gram402_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9 box36647_12_gram402_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x874287328270327072a57495a765769495747083 box36647_12_gram402_run48_eq (box36647_12_gram402_run56_eq)))))))

def box36647_12_gram402 : Tree 11 := .close 58 0x874287328270327072a57495a76576949574708380738742706174518041712082a981a9927672a5a76598547083605287427691a96170615061804181a985a672a586a4985491547154a4526052a7917691a961506176514051502185a942a674957195a465a165956482549154615421544251
private theorem box36647_12_gram402_checked : box36647_12_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram401_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram402_run (by decide +kernel)

private def box36647_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram401_right.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a16595649854825491546154215485424251))).map Grid.toRows)
private def box36647_12_gram403_run0 : Option (Grid 11) := box36647_12_gram403_run0Rows.map Grid.ofRows
private theorem box36647_12_gram403_run0_eq : (box36647_12_gram401_right.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a16595649854825491546154215485424251)) = box36647_12_gram403_run0 := by decide +kernel

private def box36647_12_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run0.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a165))).map Grid.toRows)
private def box36647_12_gram403_run8 : Option (Grid 11) := box36647_12_gram403_run8Rows.map Grid.ofRows
private theorem box36647_12_gram403_run8_eq : (box36647_12_gram403_run0.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a165)) = box36647_12_gram403_run8 := by decide +kernel

private def box36647_12_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run8.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051))).map Grid.toRows)
private def box36647_12_gram403_run16 : Option (Grid 11) := box36647_12_gram403_run16Rows.map Grid.ofRows
private theorem box36647_12_gram403_run16_eq : (box36647_12_gram403_run8.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051)) = box36647_12_gram403_run16 := by decide +kernel

private def box36647_12_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run16.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a59854925491547154))).map Grid.toRows)
private def box36647_12_gram403_run24 : Option (Grid 11) := box36647_12_gram403_run24Rows.map Grid.ofRows
private theorem box36647_12_gram403_run24_eq : (box36647_12_gram403_run16.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a59854925491547154)) = box36647_12_gram403_run24 := by decide +kernel

private def box36647_12_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run24.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a96170615061405180415021))).map Grid.toRows)
private def box36647_12_gram403_run32 : Option (Grid 11) := box36647_12_gram403_run32Rows.map Grid.ofRows
private theorem box36647_12_gram403_run32_eq : (box36647_12_gram403_run24.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a96170615061405180415021)) = box36647_12_gram403_run32 := by decide +kernel

private def box36647_12_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run32.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a76598547154708374926052))).map Grid.toRows)
private def box36647_12_gram403_run40 : Option (Grid 11) := box36647_12_gram403_run40Rows.map Grid.ofRows
private theorem box36647_12_gram403_run40_eq : (box36647_12_gram403_run32.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a76598547154708374926052)) = box36647_12_gram403_run40 := by decide +kernel

private def box36647_12_gram403_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run40.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9))).map Grid.toRows)
private def box36647_12_gram403_run48 : Option (Grid 11) := box36647_12_gram403_run48Rows.map Grid.ofRows
private theorem box36647_12_gram403_run48_eq : (box36647_12_gram403_run40.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9)) = box36647_12_gram403_run48 := by decide +kernel

private def box36647_12_gram403_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run48.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a765985471547083749260728742))).map Grid.toRows)
private def box36647_12_gram403_run56 : Option (Grid 11) := box36647_12_gram403_run56Rows.map Grid.ofRows
private theorem box36647_12_gram403_run56_eq : (box36647_12_gram403_run48.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a765985471547083749260728742)) = box36647_12_gram403_run56 := by decide +kernel

private def box36647_12_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run56.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a99276))).map Grid.toRows)
private def box36647_12_gram403_run64 : Option (Grid 11) := box36647_12_gram403_run64Rows.map Grid.ofRows
private theorem box36647_12_gram403_run64_eq : (box36647_12_gram403_run56.bind (run row36647Orientation.signs 8 0x908590755084957498547083807374929072807240728742706174514051712085a982a99276)) = box36647_12_gram403_run64 := by decide +kernel

private def box36647_12_gram403_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run64.bind (run row36647Orientation.signs 8 0x90859075508495749854708380737492907280724072))).map Grid.toRows)
private def box36647_12_gram403_run72 : Option (Grid 11) := box36647_12_gram403_run72Rows.map Grid.ofRows
private theorem box36647_12_gram403_run72_eq : (box36647_12_gram403_run64.bind (run row36647Orientation.signs 8 0x90859075508495749854708380737492907280724072)) = box36647_12_gram403_run72 := by decide +kernel

private def box36647_12_gram403_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram403_run72.bind (run row36647Orientation.signs 3 0x908590755084))).map Grid.toRows)
private def box36647_12_gram403_run80 : Option (Grid 11) := box36647_12_gram403_run80Rows.map Grid.ofRows
private theorem box36647_12_gram403_run80_eq : (box36647_12_gram403_run72.bind (run row36647Orientation.signs 3 0x908590755084)) = box36647_12_gram403_run80 := by decide +kernel

private theorem box36647_12_gram403_run : box36647_12_gram401_right.bind (run row36647Orientation.signs 83 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a16595649854825491546154215485424251) = box36647_12_gram403_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a16595649854825491546154215485424251 box36647_12_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a165 box36647_12_gram403_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051 box36647_12_gram403_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a59854925491547154 box36647_12_gram403_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a96170615061405180415021 box36647_12_gram403_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a76598547154708374926052 box36647_12_gram403_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9 box36647_12_gram403_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a765985471547083749260728742 box36647_12_gram403_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x908590755084957498547083807374929072807240728742706174514051712085a982a99276 box36647_12_gram403_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x90859075508495749854708380737492907280724072 box36647_12_gram403_run72_eq (box36647_12_gram403_run80_eq))))))))))

def box36647_12_gram403 : Tree 11 := .close 83 0x908590755084957498547083807374929072807240728742706174514051712085a982a9927672a5a76598547154708374926072874276917061506174518041712085a981a9927672a5a7659854715470837492605287427691a9617061506140518041502185a981a9927672a5985492549154715421546052a7917691a961506176514051502185a942a674957195a4657465a16595649854825491546154215485424251
private theorem box36647_12_gram403_checked : box36647_12_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram401_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram403_run (by decide +kernel)

def box36647_12_gram401 : Tree 11 := .split 15 0x82a998646052a961502182a642a6a465a265a16571652165956461546152 4 5 (69320980166923) box36647_12_gram402 box36647_12_gram403
private theorem box36647_12_gram401_checked : box36647_12_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram400_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram401_run box36647_12_gram401_left_eq box36647_12_gram401_right_eq box36647_12_gram402_checked box36647_12_gram403_checked

private def box36647_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram400_right.bind (run row36647Orientation.signs 8 0xa961312061546152215442a6a465a2659564))).map Grid.toRows)
private def box36647_12_gram404_run0 : Option (Grid 11) := box36647_12_gram404_run0Rows.map Grid.ofRows
private theorem box36647_12_gram404_run0_eq : (box36647_12_gram400_right.bind (run row36647Orientation.signs 8 0xa961312061546152215442a6a465a2659564)) = box36647_12_gram404_run0 := by decide +kernel

private def box36647_12_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram404_run0.bind (run row36647Orientation.signs 1 0xa961))).map Grid.toRows)
private def box36647_12_gram404_run8 : Option (Grid 11) := box36647_12_gram404_run8Rows.map Grid.ofRows
private theorem box36647_12_gram404_run8_eq : (box36647_12_gram404_run0.bind (run row36647Orientation.signs 1 0xa961)) = box36647_12_gram404_run8 := by decide +kernel

private theorem box36647_12_gram404_run : box36647_12_gram400_right.bind (run row36647Orientation.signs 9 0xa961312061546152215442a6a465a2659564) = box36647_12_gram404_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa961312061546152215442a6a465a2659564 box36647_12_gram404_run0_eq (box36647_12_gram404_run8_eq)

private def box36647_12_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram404_run8 0 0 4 5 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram404_left : Option (Grid 11) := box36647_12_gram404_leftRows.map Grid.ofRows
private theorem box36647_12_gram404_left_eq : splitChild? row36647Orientation.signs box36647_12_gram404_run8 0 0 4 5 (69320980166923) false = box36647_12_gram404_left := by decide +kernel

private def box36647_12_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram404_run8 0 0 4 5 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram404_right : Option (Grid 11) := box36647_12_gram404_rightRows.map Grid.ofRows
private theorem box36647_12_gram404_right_eq : splitChild? row36647Orientation.signs box36647_12_gram404_run8 0 0 4 5 (69320980166923) true = box36647_12_gram404_right := by decide +kernel

private def box36647_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram404_left.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6a465a165216595646354915461544251))).map Grid.toRows)
private def box36647_12_gram405_run0 : Option (Grid 11) := box36647_12_gram405_run0Rows.map Grid.ofRows
private theorem box36647_12_gram405_run0_eq : (box36647_12_gram404_left.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6a465a165216595646354915461544251)) = box36647_12_gram405_run0 := by decide +kernel

private def box36647_12_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram405_run0.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6))).map Grid.toRows)
private def box36647_12_gram405_run8 : Option (Grid 11) := box36647_12_gram405_run8Rows.map Grid.ofRows
private theorem box36647_12_gram405_run8_eq : (box36647_12_gram405_run0.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6)) = box36647_12_gram405_run8 := by decide +kernel

private def box36647_12_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram405_run8.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a342))).map Grid.toRows)
private def box36647_12_gram405_run16 : Option (Grid 11) := box36647_12_gram405_run16Rows.map Grid.ofRows
private theorem box36647_12_gram405_run16_eq : (box36647_12_gram405_run8.bind (run row36647Orientation.signs 8 0x321032543154316043a8639753976052a342506193a843a898546052a342)) = box36647_12_gram405_run16 := by decide +kernel

private def box36647_12_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram405_run16.bind (run row36647Orientation.signs 7 0x321032543154316043a863975397))).map Grid.toRows)
private def box36647_12_gram405_run24 : Option (Grid 11) := box36647_12_gram405_run24Rows.map Grid.ofRows
private theorem box36647_12_gram405_run24_eq : (box36647_12_gram405_run16.bind (run row36647Orientation.signs 7 0x321032543154316043a863975397)) = box36647_12_gram405_run24 := by decide +kernel

private theorem box36647_12_gram405_run : box36647_12_gram404_left.bind (run row36647Orientation.signs 31 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6a465a165216595646354915461544251) = box36647_12_gram405_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6a465a165216595646354915461544251 box36647_12_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6 box36647_12_gram405_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x321032543154316043a8639753976052a342506193a843a898546052a342 box36647_12_gram405_run16_eq (box36647_12_gram405_run24_eq)))

def box36647_12_gram405 : Tree 11 := .close 31 0x321032543154316043a8639753976052a342506193a843a898546052a34285a943a89854a961a361502185a942a6a465a165216595646354915461544251
private theorem box36647_12_gram405_checked : box36647_12_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram404_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram405_run (by decide +kernel)

private def box36647_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram404_right.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a4654265a165216595646354915461544251))).map Grid.toRows)
private def box36647_12_gram406_run0 : Option (Grid 11) := box36647_12_gram406_run0Rows.map Grid.ofRows
private theorem box36647_12_gram406_run0_eq : (box36647_12_gram404_right.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a4654265a165216595646354915461544251)) = box36647_12_gram406_run0 := by decide +kernel

private def box36647_12_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run0.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a465))).map Grid.toRows)
private def box36647_12_gram406_run8 : Option (Grid 11) := box36647_12_gram406_run8Rows.map Grid.ofRows
private theorem box36647_12_gram406_run8_eq : (box36647_12_gram406_run0.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a465)) = box36647_12_gram406_run8 := by decide +kernel

private def box36647_12_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run8.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a452))).map Grid.toRows)
private def box36647_12_gram406_run16 : Option (Grid 11) := box36647_12_gram406_run16Rows.map Grid.ofRows
private theorem box36647_12_gram406_run16_eq : (box36647_12_gram406_run8.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a452)) = box36647_12_gram406_run16 := by decide +kernel

private def box36647_12_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run16.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061))).map Grid.toRows)
private def box36647_12_gram406_run24 : Option (Grid 11) := box36647_12_gram406_run24Rows.map Grid.ofRows
private theorem box36647_12_gram406_run24_eq : (box36647_12_gram406_run16.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061)) = box36647_12_gram406_run24 := by decide +kernel

private def box36647_12_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run24.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a842969276))).map Grid.toRows)
private def box36647_12_gram406_run32 : Option (Grid 11) := box36647_12_gram406_run32Rows.map Grid.ofRows
private theorem box36647_12_gram406_run32_eq : (box36647_12_gram406_run24.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a842969276)) = box36647_12_gram406_run32 := by decide +kernel

private def box36647_12_gram406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run32.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a8539798548654))).map Grid.toRows)
private def box36647_12_gram406_run40 : Option (Grid 11) := box36647_12_gram406_run40Rows.map Grid.ofRows
private theorem box36647_12_gram406_run40_eq : (box36647_12_gram406_run32.bind (run row36647Orientation.signs 8 0x54324351325131203210539732543154956292a1316093a863a843a8539798548654)) = box36647_12_gram406_run40 := by decide +kernel

private def box36647_12_gram406_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run40.bind (run row36647Orientation.signs 8 0x543243513251312032105397325431549562))).map Grid.toRows)
private def box36647_12_gram406_run48 : Option (Grid 11) := box36647_12_gram406_run48Rows.map Grid.ofRows
private theorem box36647_12_gram406_run48_eq : (box36647_12_gram406_run40.bind (run row36647Orientation.signs 8 0x543243513251312032105397325431549562)) = box36647_12_gram406_run48 := by decide +kernel

private def box36647_12_gram406_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram406_run48.bind (run row36647Orientation.signs 1 0x5432))).map Grid.toRows)
private def box36647_12_gram406_run56 : Option (Grid 11) := box36647_12_gram406_run56Rows.map Grid.ofRows
private theorem box36647_12_gram406_run56_eq : (box36647_12_gram406_run48.bind (run row36647Orientation.signs 1 0x5432)) = box36647_12_gram406_run56 := by decide +kernel

private theorem box36647_12_gram406_run : box36647_12_gram404_right.bind (run row36647Orientation.signs 57 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a4654265a165216595646354915461544251) = box36647_12_gram406_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a4654265a165216595646354915461544251 box36647_12_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a465 box36647_12_gram406_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a452 box36647_12_gram406_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061 box36647_12_gram406_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a842969276 box36647_12_gram406_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x54324351325131203210539732543154956292a1316093a863a843a8539798548654 box36647_12_gram406_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x543243513251312032105397325431549562 box36647_12_gram406_run48_eq (box36647_12_gram406_run56_eq)))))))

def box36647_12_gram406 : Tree 11 := .close 57 0x54324351325131203210539732543154956292a1316093a863a843a853979854865491549562a34285a993a843a8429692769854769295626052a34292a1a9615061327085a943a89276985491547062a4526052a961a36150617651502185a9a4654265a165216595646354915461544251
private theorem box36647_12_gram406_checked : box36647_12_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram406_run (by decide +kernel)

def box36647_12_gram404 : Tree 11 := .split 9 0xa961312061546152215442a6a465a2659564 4 5 (69320980166923) box36647_12_gram405 box36647_12_gram406
private theorem box36647_12_gram404_checked : box36647_12_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram400_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram404_run box36647_12_gram404_left_eq box36647_12_gram404_right_eq box36647_12_gram405_checked box36647_12_gram406_checked

def box36647_12_gram400 : Tree 11 := .split 10 0x2154425142a621a661949154a496869498649564 5 6 (112815980040712) box36647_12_gram401 box36647_12_gram404
private theorem box36647_12_gram400_checked : box36647_12_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram399_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram400_run box36647_12_gram400_left_eq box36647_12_gram400_right_eq box36647_12_gram401_checked box36647_12_gram404_checked

private def box36647_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram399_right.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154a4526152425142a621a6a46561949564))).map Grid.toRows)
private def box36647_12_gram407_run0 : Option (Grid 11) := box36647_12_gram407_run0Rows.map Grid.ofRows
private theorem box36647_12_gram407_run0_eq : (box36647_12_gram399_right.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154a4526152425142a621a6a46561949564)) = box36647_12_gram407_run0 := by decide +kernel

private def box36647_12_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_run0.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154))).map Grid.toRows)
private def box36647_12_gram407_run8 : Option (Grid 11) := box36647_12_gram407_run8Rows.map Grid.ofRows
private theorem box36647_12_gram407_run8_eq : (box36647_12_gram407_run0.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154)) = box36647_12_gram407_run8 := by decide +kernel

private def box36647_12_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_run8.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a452))).map Grid.toRows)
private def box36647_12_gram407_run16 : Option (Grid 11) := box36647_12_gram407_run16Rows.map Grid.ofRows
private theorem box36647_12_gram407_run16_eq : (box36647_12_gram407_run8.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a452)) = box36647_12_gram407_run16 := by decide +kernel

private def box36647_12_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_run16.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6))).map Grid.toRows)
private def box36647_12_gram407_run24 : Option (Grid 11) := box36647_12_gram407_run24Rows.map Grid.ofRows
private theorem box36647_12_gram407_run24_eq : (box36647_12_gram407_run16.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6)) = box36647_12_gram407_run24 := by decide +kernel

private def box36647_12_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_run24.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465))).map Grid.toRows)
private def box36647_12_gram407_run32 : Option (Grid 11) := box36647_12_gram407_run32Rows.map Grid.ofRows
private theorem box36647_12_gram407_run32_eq : (box36647_12_gram407_run24.bind (run row36647Orientation.signs 8 0x85a9615421549564915461526542a96142a6a465)) = box36647_12_gram407_run32 := by decide +kernel

private def box36647_12_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_run32.bind (run row36647Orientation.signs 2 0x85a96154))).map Grid.toRows)
private def box36647_12_gram407_run40 : Option (Grid 11) := box36647_12_gram407_run40Rows.map Grid.ofRows
private theorem box36647_12_gram407_run40_eq : (box36647_12_gram407_run32.bind (run row36647Orientation.signs 2 0x85a96154)) = box36647_12_gram407_run40 := by decide +kernel

private theorem box36647_12_gram407_run : box36647_12_gram399_right.bind (run row36647Orientation.signs 42 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154a4526152425142a621a6a46561949564) = box36647_12_gram407_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154a4526152425142a621a6a46561949564 box36647_12_gram407_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154 box36647_12_gram407_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a452 box36647_12_gram407_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6 box36647_12_gram407_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x85a9615421549564915461526542a96142a6a465 box36647_12_gram407_run32_eq (box36647_12_gram407_run40_eq)))))

private def box36647_12_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram407_run40 0 0 5 6 (115004012354786) false).map Grid.toRows)
private def box36647_12_gram407_left : Option (Grid 11) := box36647_12_gram407_leftRows.map Grid.ofRows
private theorem box36647_12_gram407_left_eq : splitChild? row36647Orientation.signs box36647_12_gram407_run40 0 0 5 6 (115004012354786) false = box36647_12_gram407_left := by decide +kernel

private def box36647_12_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram407_run40 0 0 5 6 (115004012354786) true).map Grid.toRows)
private def box36647_12_gram407_right : Option (Grid 11) := box36647_12_gram407_rightRows.map Grid.ofRows
private theorem box36647_12_gram407_right_eq : splitChild? row36647Orientation.signs box36647_12_gram407_run40 0 0 5 6 (115004012354786) true = box36647_12_gram407_right := by decide +kernel

private def box36647_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_left.bind (run row36647Orientation.signs 2 0x54616152))).map Grid.toRows)
private def box36647_12_gram408_run0 : Option (Grid 11) := box36647_12_gram408_run0Rows.map Grid.ofRows
private theorem box36647_12_gram408_run0_eq : (box36647_12_gram407_left.bind (run row36647Orientation.signs 2 0x54616152)) = box36647_12_gram408_run0 := by decide +kernel

private theorem box36647_12_gram408_run : box36647_12_gram407_left.bind (run row36647Orientation.signs 2 0x54616152) = box36647_12_gram408_run0 :=
  box36647_12_gram408_run0_eq

def box36647_12_gram408 : Tree 11 := .close 2 0x54616152
private theorem box36647_12_gram408_checked : box36647_12_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram407_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram408_run (by decide +kernel)

private def box36647_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram407_right.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a165716521659564985491546154a45261526052a96195615021))).map Grid.toRows)
private def box36647_12_gram409_run0 : Option (Grid 11) := box36647_12_gram409_run0Rows.map Grid.ofRows
private theorem box36647_12_gram409_run0_eq : (box36647_12_gram407_right.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a165716521659564985491546154a45261526052a96195615021)) = box36647_12_gram409_run0 := by decide +kernel

private def box36647_12_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a1657165216595649854))).map Grid.toRows)
private def box36647_12_gram409_run8 : Option (Grid 11) := box36647_12_gram409_run8Rows.map Grid.ofRows
private theorem box36647_12_gram409_run8_eq : (box36647_12_gram409_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a1657165216595649854)) = box36647_12_gram409_run8 := by decide +kernel

private def box36647_12_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a6))).map Grid.toRows)
private def box36647_12_gram409_run16 : Option (Grid 11) := box36647_12_gram409_run16Rows.map Grid.ofRows
private theorem box36647_12_gram409_run16_eq : (box36647_12_gram409_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a6)) = box36647_12_gram409_run16 := by decide +kernel

private def box36647_12_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run16.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052))).map Grid.toRows)
private def box36647_12_gram409_run24 : Option (Grid 11) := box36647_12_gram409_run24Rows.map Grid.ofRows
private theorem box36647_12_gram409_run24_eq : (box36647_12_gram409_run16.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052)) = box36647_12_gram409_run24 := by decide +kernel

private def box36647_12_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run24.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a49564))).map Grid.toRows)
private def box36647_12_gram409_run32 : Option (Grid 11) := box36647_12_gram409_run32Rows.map Grid.ofRows
private theorem box36647_12_gram409_run32_eq : (box36647_12_gram409_run24.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a49564)) = box36647_12_gram409_run32 := by decide +kernel

private def box36647_12_gram409_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run32.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a9))).map Grid.toRows)
private def box36647_12_gram409_run40 : Option (Grid 11) := box36647_12_gram409_run40Rows.map Grid.ofRows
private theorem box36647_12_gram409_run40_eq : (box36647_12_gram409_run32.bind (run row36647Orientation.signs 8 0x40854075508470838073874254617061765174514251405180415021821085a981a9)) = box36647_12_gram409_run40 := by decide +kernel

private def box36647_12_gram409_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run40.bind (run row36647Orientation.signs 8 0x408540755084708380738742546170617651))).map Grid.toRows)
private def box36647_12_gram409_run48 : Option (Grid 11) := box36647_12_gram409_run48Rows.map Grid.ofRows
private theorem box36647_12_gram409_run48_eq : (box36647_12_gram409_run40.bind (run row36647Orientation.signs 8 0x408540755084708380738742546170617651)) = box36647_12_gram409_run48 := by decide +kernel

private def box36647_12_gram409_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram409_run48.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_12_gram409_run56 : Option (Grid 11) := box36647_12_gram409_run56Rows.map Grid.ofRows
private theorem box36647_12_gram409_run56_eq : (box36647_12_gram409_run48.bind (run row36647Orientation.signs 1 0x4085)) = box36647_12_gram409_run56 := by decide +kernel

private theorem box36647_12_gram409_run : box36647_12_gram407_right.bind (run row36647Orientation.signs 57 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a165716521659564985491546154a45261526052a96195615021) = box36647_12_gram409_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a165716521659564985491546154a45261526052a96195615021 box36647_12_gram409_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a1657165216595649854 box36647_12_gram409_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a6 box36647_12_gram409_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052 box36647_12_gram409_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a49564 box36647_12_gram409_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x40854075508470838073874254617061765174514251405180415021821085a981a9 box36647_12_gram409_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x408540755084708380738742546170617651 box36647_12_gram409_run48_eq (box36647_12_gram409_run56_eq)))))))

def box36647_12_gram409 : Tree 11 := .close 57 0x40854075508470838073874254617061765174514251405180415021821085a981a942a674957195a465a165806586a4956498547254915461542154a45264526052a9615461506174514051502185a942a67495a465a265a165716521659564985491546154a45261526052a96195615021
private theorem box36647_12_gram409_checked : box36647_12_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram407_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram409_run (by decide +kernel)

def box36647_12_gram407 : Tree 11 := .split 42 0x85a9615421549564915461526542a96142a6a465a265a1659864956461546152654242a6a465a26586a4654242a6a465a265a4526542425142a621656194219492549154a4526152425142a621a6a46561949564 5 6 (115004012354786) box36647_12_gram408 box36647_12_gram409
private theorem box36647_12_gram407_checked : box36647_12_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram399_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram407_run box36647_12_gram407_left_eq box36647_12_gram407_right_eq box36647_12_gram408_checked box36647_12_gram409_checked

def box36647_12_gram399 : Tree 11 := .split 2 0x91549564 4 6 (-187378836967209) box36647_12_gram400 box36647_12_gram407
private theorem box36647_12_gram399_checked : box36647_12_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram385_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram399_run box36647_12_gram399_left_eq box36647_12_gram399_right_eq box36647_12_gram400_checked box36647_12_gram407_checked

def box36647_12_gram385 : Tree 11 := .split 3 0x85a69276a265 4 5 (63107408756382) box36647_12_gram386 box36647_12_gram399
theorem box36647_12_gram385_checked : box36647_12_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram384_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram385_run box36647_12_gram385_left_eq box36647_12_gram385_right_eq box36647_12_gram386_checked box36647_12_gram399_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
