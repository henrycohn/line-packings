module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

/-! # Gram checks for row 27768 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram56_left.bind (run row27768Orientation.signs 1 0xa271))).map Grid.toRows)
private def box27768_11_gram57_run0 : Option (Grid 12) := box27768_11_gram57_run0Rows.map Grid.ofRows
private theorem box27768_11_gram57_run0_eq : (box27768_11_gram56_left.bind (run row27768Orientation.signs 1 0xa271)) = box27768_11_gram57_run0 := by decide +kernel

private theorem box27768_11_gram57_run : box27768_11_gram56_left.bind (run row27768Orientation.signs 1 0xa271) = box27768_11_gram57_run0 :=
  box27768_11_gram57_run0_eq

private def box27768_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram57_run0 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box27768_11_gram57_left : Option (Grid 12) := box27768_11_gram57_leftRows.map Grid.ofRows
private theorem box27768_11_gram57_left_eq : splitChild? row27768Orientation.signs box27768_11_gram57_run0 0 0 0 5 (141247229609602) false = box27768_11_gram57_left := by decide +kernel

private def box27768_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram57_run0 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box27768_11_gram57_right : Option (Grid 12) := box27768_11_gram57_rightRows.map Grid.ofRows
private theorem box27768_11_gram57_right_eq : splitChild? row27768Orientation.signs box27768_11_gram57_run0 0 0 0 5 (141247229609602) true = box27768_11_gram57_right := by decide +kernel

private def box27768_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram57_left.bind (run row27768Orientation.signs 5 0xa08373a27642a3213250))).map Grid.toRows)
private def box27768_11_gram58_run0 : Option (Grid 12) := box27768_11_gram58_run0Rows.map Grid.ofRows
private theorem box27768_11_gram58_run0_eq : (box27768_11_gram57_left.bind (run row27768Orientation.signs 5 0xa08373a27642a3213250)) = box27768_11_gram58_run0 := by decide +kernel

private theorem box27768_11_gram58_run : box27768_11_gram57_left.bind (run row27768Orientation.signs 5 0xa08373a27642a3213250) = box27768_11_gram58_run0 :=
  box27768_11_gram58_run0_eq

private def box27768_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram58_run0 0 0 1 2 (41614309046434) false).map Grid.toRows)
private def box27768_11_gram58_left : Option (Grid 12) := box27768_11_gram58_leftRows.map Grid.ofRows
private theorem box27768_11_gram58_left_eq : splitChild? row27768Orientation.signs box27768_11_gram58_run0 0 0 1 2 (41614309046434) false = box27768_11_gram58_left := by decide +kernel

private def box27768_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram58_run0 0 0 1 2 (41614309046434) true).map Grid.toRows)
private def box27768_11_gram58_right : Option (Grid 12) := box27768_11_gram58_rightRows.map Grid.ofRows
private theorem box27768_11_gram58_right_eq : splitChild? row27768Orientation.signs box27768_11_gram58_run0 0 0 1 2 (41614309046434) true = box27768_11_gram58_right := by decide +kernel

private def box27768_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram58_left.bind (run row27768Orientation.signs 3 0xa27182103210))).map Grid.toRows)
private def box27768_11_gram59_run0 : Option (Grid 12) := box27768_11_gram59_run0Rows.map Grid.ofRows
private theorem box27768_11_gram59_run0_eq : (box27768_11_gram58_left.bind (run row27768Orientation.signs 3 0xa27182103210)) = box27768_11_gram59_run0 := by decide +kernel

private theorem box27768_11_gram59_run : box27768_11_gram58_left.bind (run row27768Orientation.signs 3 0xa27182103210) = box27768_11_gram59_run0 :=
  box27768_11_gram59_run0_eq

private def box27768_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram59_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27768_11_gram59_left : Option (Grid 12) := box27768_11_gram59_leftRows.map Grid.ofRows
private theorem box27768_11_gram59_left_eq : splitChild? row27768Orientation.signs box27768_11_gram59_run0 0 0 0 5 (130084915540918) false = box27768_11_gram59_left := by decide +kernel

private def box27768_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram59_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27768_11_gram59_right : Option (Grid 12) := box27768_11_gram59_rightRows.map Grid.ofRows
private theorem box27768_11_gram59_right_eq : splitChild? row27768Orientation.signs box27768_11_gram59_run0 0 0 0 5 (130084915540918) true = box27768_11_gram59_right := by decide +kernel

private def box27768_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram59_left.bind (run row27768Orientation.signs 32 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b593859385a2a152983282a1a271a6217621752182a0964095407564b2647154615480a3925390536472a352a1526152a052605275324251405175217321325053105210))).map Grid.toRows)
private def box27768_11_gram60_run0 : Option (Grid 12) := box27768_11_gram60_run0Rows.map Grid.ofRows
private theorem box27768_11_gram60_run0_eq : (box27768_11_gram59_left.bind (run row27768Orientation.signs 32 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b593859385a2a152983282a1a271a6217621752182a0964095407564b2647154615480a3925390536472a352a1526152a052605275324251405175217321325053105210)) = box27768_11_gram60_run0 := by decide +kernel

private def box27768_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram60_run0.bind (run row27768Orientation.signs 20 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b5938593))).map Grid.toRows)
private def box27768_11_gram60_run32 : Option (Grid 12) := box27768_11_gram60_run32Rows.map Grid.ofRows
private theorem box27768_11_gram60_run32_eq : (box27768_11_gram60_run0.bind (run row27768Orientation.signs 20 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b5938593)) = box27768_11_gram60_run32 := by decide +kernel

private theorem box27768_11_gram60_run : box27768_11_gram59_left.bind (run row27768Orientation.signs 52 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b593859385a2a152983282a1a271a6217621752182a0964095407564b2647154615480a3925390536472a352a1526152a052605275324251405175217321325053105210) = box27768_11_gram60_run32 :=
  run_from_eq row27768Orientation.signs 32 20 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b593859385a2a152983282a1a271a6217621752182a0964095407564b2647154615480a3925390536472a352a1526152a052605275324251405175217321325053105210 box27768_11_gram60_run0_eq (box27768_11_gram60_run32_eq)

def box27768_11_gram60 : Tree 12 := .close 52 0x92b882b6b285b5939853925385a28672764282a1a27186b9b3a882b6427686a5b2857154b593859385a2a152983282a1a271a6217621752182a0964095407564b2647154615480a3925390536472a352a1526152a052605275324251405175217321325053105210
private theorem box27768_11_gram60_checked : box27768_11_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram60_run (by decide +kernel)

private def box27768_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram59_right.bind (run row27768Orientation.signs 7 0x4390905395409053405191505310))).map Grid.toRows)
private def box27768_11_gram61_run0 : Option (Grid 12) := box27768_11_gram61_run0Rows.map Grid.ofRows
private theorem box27768_11_gram61_run0_eq : (box27768_11_gram59_right.bind (run row27768Orientation.signs 7 0x4390905395409053405191505310)) = box27768_11_gram61_run0 := by decide +kernel

private theorem box27768_11_gram61_run : box27768_11_gram59_right.bind (run row27768Orientation.signs 7 0x4390905395409053405191505310) = box27768_11_gram61_run0 :=
  box27768_11_gram61_run0_eq

private def box27768_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram61_run0 0 0 1 2 (33555139725766) false).map Grid.toRows)
private def box27768_11_gram61_left : Option (Grid 12) := box27768_11_gram61_leftRows.map Grid.ofRows
private theorem box27768_11_gram61_left_eq : splitChild? row27768Orientation.signs box27768_11_gram61_run0 0 0 1 2 (33555139725766) false = box27768_11_gram61_left := by decide +kernel

private def box27768_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram61_run0 0 0 1 2 (33555139725766) true).map Grid.toRows)
private def box27768_11_gram61_right : Option (Grid 12) := box27768_11_gram61_rightRows.map Grid.ofRows
private theorem box27768_11_gram61_right_eq : splitChild? row27768Orientation.signs box27768_11_gram61_run0 0 0 1 2 (33555139725766) true = box27768_11_gram61_right := by decide +kernel

private def box27768_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram61_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_11_gram62_run0 : Option (Grid 12) := box27768_11_gram62_run0Rows.map Grid.ofRows
private theorem box27768_11_gram62_run0_eq : (box27768_11_gram61_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_11_gram62_run0 := by decide +kernel

private theorem box27768_11_gram62_run : box27768_11_gram61_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_11_gram62_run0 :=
  box27768_11_gram62_run0_eq

def box27768_11_gram62 : Tree 12 := .close 3 0x647242515210
private theorem box27768_11_gram62_checked : box27768_11_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram62_run (by decide +kernel)

private def box27768_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram61_right.bind (run row27768Orientation.signs 32 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a2718621762175214276715484936372b16298327532803282a1a271762175217321632182a06150b3a8b264715480a3a083925364726152a05260527532703242517521a3217321821052103210))).map Grid.toRows)
private def box27768_11_gram63_run0 : Option (Grid 12) := box27768_11_gram63_run0Rows.map Grid.ofRows
private theorem box27768_11_gram63_run0_eq : (box27768_11_gram61_right.bind (run row27768Orientation.signs 32 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a2718621762175214276715484936372b16298327532803282a1a271762175217321632182a06150b3a8b264715480a3a083925364726152a05260527532703242517521a3217321821052103210)) = box27768_11_gram63_run0 := by decide +kernel

private def box27768_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram63_run0.bind (run row27768Orientation.signs 32 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a271862176217521427671548493))).map Grid.toRows)
private def box27768_11_gram63_run32 : Option (Grid 12) := box27768_11_gram63_run32Rows.map Grid.ofRows
private theorem box27768_11_gram63_run32_eq : (box27768_11_gram63_run0.bind (run row27768Orientation.signs 32 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a271862176217521427671548493)) = box27768_11_gram63_run32 := by decide +kernel

private def box27768_11_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram63_run32.bind (run row27768Orientation.signs 25 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154))).map Grid.toRows)
private def box27768_11_gram63_run64 : Option (Grid 12) := box27768_11_gram63_run64Rows.map Grid.ofRows
private theorem box27768_11_gram63_run64_eq : (box27768_11_gram63_run32.bind (run row27768Orientation.signs 25 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154)) = box27768_11_gram63_run64 := by decide +kernel

private theorem box27768_11_gram63_run : box27768_11_gram61_right.bind (run row27768Orientation.signs 89 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a2718621762175214276715484936372b16298327532803282a1a271762175217321632182a06150b3a8b264715480a3a083925364726152a05260527532703242517521a3217321821052103210) = box27768_11_gram63_run64 :=
  run_from_eq row27768Orientation.signs 32 57 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a2718621762175214276715484936372b16298327532803282a1a271762175217321632182a06150b3a8b264715480a3a083925364726152a05260527532703242517521a3217321821052103210 box27768_11_gram63_run0_eq (run_from_eq row27768Orientation.signs 32 25 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a271862176217521427671548493 box27768_11_gram63_run32_eq (box27768_11_gram63_run64_eq))

def box27768_11_gram63 : Tree 12 := .close 89 0x428784b682b686b484b0b4908640b084b0646072704284b0b4904276b084b0646072704276218021b4908490615042767154b4926072b062704275328432813287a182a1b281a271762175217321615082b642767154b1936072b362b162704282a1b281a2718621762175214276715484936372b16298327532803282a1a271762175217321632182a06150b3a8b264715480a3a083925364726152a05260527532703242517521a3217321821052103210
private theorem box27768_11_gram63_checked : box27768_11_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram63_run (by decide +kernel)

def box27768_11_gram61 : Tree 12 := .split 7 0x4390905395409053405191505310 1 2 (33555139725766) box27768_11_gram62 box27768_11_gram63
private theorem box27768_11_gram61_checked : box27768_11_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram61_run box27768_11_gram61_left_eq box27768_11_gram61_right_eq box27768_11_gram62_checked box27768_11_gram63_checked

def box27768_11_gram59 : Tree 12 := .split 3 0xa27182103210 0 5 (130084915540918) box27768_11_gram60 box27768_11_gram61
private theorem box27768_11_gram59_checked : box27768_11_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram59_run box27768_11_gram59_left_eq box27768_11_gram59_right_eq box27768_11_gram60_checked box27768_11_gram61_checked

private def box27768_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram58_right.bind (run row27768Orientation.signs 3 0x6372a3213210))).map Grid.toRows)
private def box27768_11_gram64_run0 : Option (Grid 12) := box27768_11_gram64_run0Rows.map Grid.ofRows
private theorem box27768_11_gram64_run0_eq : (box27768_11_gram58_right.bind (run row27768Orientation.signs 3 0x6372a3213210)) = box27768_11_gram64_run0 := by decide +kernel

private theorem box27768_11_gram64_run : box27768_11_gram58_right.bind (run row27768Orientation.signs 3 0x6372a3213210) = box27768_11_gram64_run0 :=
  box27768_11_gram64_run0_eq

private def box27768_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram64_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27768_11_gram64_left : Option (Grid 12) := box27768_11_gram64_leftRows.map Grid.ofRows
private theorem box27768_11_gram64_left_eq : splitChild? row27768Orientation.signs box27768_11_gram64_run0 0 0 0 5 (130084915540918) false = box27768_11_gram64_left := by decide +kernel

private def box27768_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram64_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27768_11_gram64_right : Option (Grid 12) := box27768_11_gram64_rightRows.map Grid.ofRows
private theorem box27768_11_gram64_right_eq : splitChild? row27768Orientation.signs box27768_11_gram64_run0 0 0 0 5 (130084915540918) true = box27768_11_gram64_right := by decide +kernel

private def box27768_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram64_left.bind (run row27768Orientation.signs 13 0x9154954090539540905395409053435091509540a05440515310))).map Grid.toRows)
private def box27768_11_gram65_run0 : Option (Grid 12) := box27768_11_gram65_run0Rows.map Grid.ofRows
private theorem box27768_11_gram65_run0_eq : (box27768_11_gram64_left.bind (run row27768Orientation.signs 13 0x9154954090539540905395409053435091509540a05440515310)) = box27768_11_gram65_run0 := by decide +kernel

private theorem box27768_11_gram65_run : box27768_11_gram64_left.bind (run row27768Orientation.signs 13 0x9154954090539540905395409053435091509540a05440515310) = box27768_11_gram65_run0 :=
  box27768_11_gram65_run0_eq

private def box27768_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram65_run0 0 0 1 2 (49673478367102) false).map Grid.toRows)
private def box27768_11_gram65_left : Option (Grid 12) := box27768_11_gram65_leftRows.map Grid.ofRows
private theorem box27768_11_gram65_left_eq : splitChild? row27768Orientation.signs box27768_11_gram65_run0 0 0 1 2 (49673478367102) false = box27768_11_gram65_left := by decide +kernel

private def box27768_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram65_run0 0 0 1 2 (49673478367102) true).map Grid.toRows)
private def box27768_11_gram65_right : Option (Grid 12) := box27768_11_gram65_rightRows.map Grid.ofRows
private theorem box27768_11_gram65_right_eq : splitChild? row27768Orientation.signs box27768_11_gram65_run0 0 0 1 2 (49673478367102) true = box27768_11_gram65_right := by decide +kernel

private def box27768_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram65_left.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a597547154859363726072b162974298327532803287a182a1a271a6217521a32173216321702182a0b764b264715480a3925364726152a052605275327032a2714251732152103210))).map Grid.toRows)
private def box27768_11_gram66_run0 : Option (Grid 12) := box27768_11_gram66_run0Rows.map Grid.ofRows
private theorem box27768_11_gram66_run0_eq : (box27768_11_gram65_left.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a597547154859363726072b162974298327532803287a182a1a271a6217521a32173216321702182a0b764b264715480a3925364726152a052605275327032a2714251732152103210)) = box27768_11_gram66_run0 := by decide +kernel

private def box27768_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram66_run0.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a59754715485936372))).map Grid.toRows)
private def box27768_11_gram66_run32 : Option (Grid 12) := box27768_11_gram66_run32Rows.map Grid.ofRows
private theorem box27768_11_gram66_run32_eq : (box27768_11_gram66_run0.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a59754715485936372)) = box27768_11_gram66_run32 := by decide +kernel

private def box27768_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram66_run32.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021))).map Grid.toRows)
private def box27768_11_gram66_run64 : Option (Grid 12) := box27768_11_gram66_run64Rows.map Grid.ofRows
private theorem box27768_11_gram66_run64_eq : (box27768_11_gram66_run32.bind (run row27768Orientation.signs 32 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021)) = box27768_11_gram66_run64 := by decide +kernel

private def box27768_11_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram66_run64.bind (run row27768Orientation.signs 2 0x73b973b8))).map Grid.toRows)
private def box27768_11_gram66_run96 : Option (Grid 12) := box27768_11_gram66_run96Rows.map Grid.ofRows
private theorem box27768_11_gram66_run96_eq : (box27768_11_gram66_run64.bind (run row27768Orientation.signs 2 0x73b973b8)) = box27768_11_gram66_run96 := by decide +kernel

private theorem box27768_11_gram66_run : box27768_11_gram65_left.bind (run row27768Orientation.signs 98 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a597547154859363726072b162974298327532803287a182a1a271a6217521a32173216321702182a0b764b264715480a3925364726152a052605275327032a2714251732152103210) = box27768_11_gram66_run96 :=
  run_from_eq row27768Orientation.signs 32 66 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a597547154859363726072b162974298327532803287a182a1a271a6217521a32173216321702182a0b764b264715480a3925364726152a052605275327032a2714251732152103210 box27768_11_gram66_run0_eq (run_from_eq row27768Orientation.signs 32 34 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a59754715485936372 box27768_11_gram66_run32_eq (run_from_eq row27768Orientation.signs 32 2 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021 box27768_11_gram66_run64_eq (box27768_11_gram66_run96_eq)))

def box27768_11_gram66 : Tree 12 := .close 98 0x73b973b8b3a897b6ba6576b4b764b364b593b7818721a6217621a321b49096506350b340b0a982b67154b1936072b362b162b062a952753287a1ba81b2817321a0217021b4906350b3a882b6b1767154b193ba83a983b083b792b4926072b362b06282a1b781b281a271862176217521a32170216350b3a882b686a597547154859363726072b162974298327532803287a182a1a271a6217521a32173216321702182a0b764b264715480a3925364726152a052605275327032a2714251732152103210
private theorem box27768_11_gram66_checked : box27768_11_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram66_run (by decide +kernel)

private def box27768_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram65_right.bind (run row27768Orientation.signs 32 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621a32186b996b898b682b686a5715485939832753282a1a271a6217321965096408230b264715480a39053615260527532a27142519231a3217321532152103210))).map Grid.toRows)
private def box27768_11_gram67_run0 : Option (Grid 12) := box27768_11_gram67_run0Rows.map Grid.ofRows
private theorem box27768_11_gram67_run0_eq : (box27768_11_gram65_right.bind (run row27768Orientation.signs 32 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621a32186b996b898b682b686a5715485939832753282a1a271a6217321965096408230b264715480a39053615260527532a27142519231a3217321532152103210)) = box27768_11_gram67_run0 := by decide +kernel

private def box27768_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram67_run0.bind (run row27768Orientation.signs 14 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621))).map Grid.toRows)
private def box27768_11_gram67_run32 : Option (Grid 12) := box27768_11_gram67_run32Rows.map Grid.ofRows
private theorem box27768_11_gram67_run32_eq : (box27768_11_gram67_run0.bind (run row27768Orientation.signs 14 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621)) = box27768_11_gram67_run32 := by decide +kernel

private theorem box27768_11_gram67_run : box27768_11_gram65_right.bind (run row27768Orientation.signs 46 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621a32186b996b898b682b686a5715485939832753282a1a271a6217321965096408230b264715480a39053615260527532a27142519231a3217321532152103210) = box27768_11_gram67_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621a32186b996b898b682b686a5715485939832753282a1a271a6217321965096408230b264715480a39053615260527532a27142519231a3217321532152103210 box27768_11_gram67_run0_eq (box27768_11_gram67_run32_eq)

def box27768_11_gram67 : Tree 12 := .close 46 0x218686a5216582a38593a28385a2a3826182813282a1a2718261a621a32186b996b898b682b686a5715485939832753282a1a271a6217321965096408230b264715480a39053615260527532a27142519231a3217321532152103210
private theorem box27768_11_gram67_checked : box27768_11_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram67_run (by decide +kernel)

def box27768_11_gram65 : Tree 12 := .split 13 0x9154954090539540905395409053435091509540a05440515310 1 2 (49673478367102) box27768_11_gram66 box27768_11_gram67
private theorem box27768_11_gram65_checked : box27768_11_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram65_run box27768_11_gram65_left_eq box27768_11_gram65_right_eq box27768_11_gram66_checked box27768_11_gram67_checked

private def box27768_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram64_right.bind (run row27768Orientation.signs 21 0x915480a39053954090539540a09590539540905395409053a95295409253905340514350915053105210))).map Grid.toRows)
private def box27768_11_gram68_run0 : Option (Grid 12) := box27768_11_gram68_run0Rows.map Grid.ofRows
private theorem box27768_11_gram68_run0_eq : (box27768_11_gram64_right.bind (run row27768Orientation.signs 21 0x915480a39053954090539540a09590539540905395409053a95295409253905340514350915053105210)) = box27768_11_gram68_run0 := by decide +kernel

private theorem box27768_11_gram68_run : box27768_11_gram64_right.bind (run row27768Orientation.signs 21 0x915480a39053954090539540a09590539540905395409053a95295409253905340514350915053105210) = box27768_11_gram68_run0 :=
  box27768_11_gram68_run0_eq

private def box27768_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram68_run0 0 0 1 2 (49673478367102) false).map Grid.toRows)
private def box27768_11_gram68_left : Option (Grid 12) := box27768_11_gram68_leftRows.map Grid.ofRows
private theorem box27768_11_gram68_left_eq : splitChild? row27768Orientation.signs box27768_11_gram68_run0 0 0 1 2 (49673478367102) false = box27768_11_gram68_left := by decide +kernel

private def box27768_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram68_run0 0 0 1 2 (49673478367102) true).map Grid.toRows)
private def box27768_11_gram68_right : Option (Grid 12) := box27768_11_gram68_rightRows.map Grid.ofRows
private theorem box27768_11_gram68_right_eq : splitChild? row27768Orientation.signs box27768_11_gram68_run0 0 0 1 2 (49673478367102) true = box27768_11_gram68_right := by decide +kernel

private def box27768_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram68_left.bind (run row27768Orientation.signs 32 0x63a8a69898b686a5a6858593a95385a2a382983282a1a2718261a621a32186b996b898b686a5715485939832753282a1a271a621732163219650964063408230715480a3615260527532a032a2719231a321732152103210))).map Grid.toRows)
private def box27768_11_gram69_run0 : Option (Grid 12) := box27768_11_gram69_run0Rows.map Grid.ofRows
private theorem box27768_11_gram69_run0_eq : (box27768_11_gram68_left.bind (run row27768Orientation.signs 32 0x63a8a69898b686a5a6858593a95385a2a382983282a1a2718261a621a32186b996b898b686a5715485939832753282a1a271a621732163219650964063408230715480a3615260527532a032a2719231a321732152103210)) = box27768_11_gram69_run0 := by decide +kernel

private def box27768_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram69_run0.bind (run row27768Orientation.signs 12 0x63a8a69898b686a5a6858593a95385a2a382983282a1a271))).map Grid.toRows)
private def box27768_11_gram69_run32 : Option (Grid 12) := box27768_11_gram69_run32Rows.map Grid.ofRows
private theorem box27768_11_gram69_run32_eq : (box27768_11_gram69_run0.bind (run row27768Orientation.signs 12 0x63a8a69898b686a5a6858593a95385a2a382983282a1a271)) = box27768_11_gram69_run32 := by decide +kernel

private theorem box27768_11_gram69_run : box27768_11_gram68_left.bind (run row27768Orientation.signs 44 0x63a8a69898b686a5a6858593a95385a2a382983282a1a2718261a621a32186b996b898b686a5715485939832753282a1a271a621732163219650964063408230715480a3615260527532a032a2719231a321732152103210) = box27768_11_gram69_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0x63a8a69898b686a5a6858593a95385a2a382983282a1a2718261a621a32186b996b898b686a5715485939832753282a1a271a621732163219650964063408230715480a3615260527532a032a2719231a321732152103210 box27768_11_gram69_run0_eq (box27768_11_gram69_run32_eq)

def box27768_11_gram69 : Tree 12 := .close 44 0x63a8a69898b686a5a6858593a95385a2a382983282a1a2718261a621a32186b996b898b686a5715485939832753282a1a271a621732163219650964063408230715480a3615260527532a032a2719231a321732152103210
private theorem box27768_11_gram69_checked : box27768_11_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram69_run (by decide +kernel)

private def box27768_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram68_right.bind (run row27768Orientation.signs 21 0x86b996b898b6983282a1a271862196509640715461526052753282a1a271923173218230821052103210))).map Grid.toRows)
private def box27768_11_gram70_run0 : Option (Grid 12) := box27768_11_gram70_run0Rows.map Grid.ofRows
private theorem box27768_11_gram70_run0_eq : (box27768_11_gram68_right.bind (run row27768Orientation.signs 21 0x86b996b898b6983282a1a271862196509640715461526052753282a1a271923173218230821052103210)) = box27768_11_gram70_run0 := by decide +kernel

private theorem box27768_11_gram70_run : box27768_11_gram68_right.bind (run row27768Orientation.signs 21 0x86b996b898b6983282a1a271862196509640715461526052753282a1a271923173218230821052103210) = box27768_11_gram70_run0 :=
  box27768_11_gram70_run0_eq

def box27768_11_gram70 : Tree 12 := .close 21 0x86b996b898b6983282a1a271862196509640715461526052753282a1a271923173218230821052103210
private theorem box27768_11_gram70_checked : box27768_11_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram70_run (by decide +kernel)

def box27768_11_gram68 : Tree 12 := .split 21 0x915480a39053954090539540a09590539540905395409053a95295409253905340514350915053105210 1 2 (49673478367102) box27768_11_gram69 box27768_11_gram70
private theorem box27768_11_gram68_checked : box27768_11_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram68_run box27768_11_gram68_left_eq box27768_11_gram68_right_eq box27768_11_gram69_checked box27768_11_gram70_checked

def box27768_11_gram64 : Tree 12 := .split 3 0x6372a3213210 0 5 (130084915540918) box27768_11_gram65 box27768_11_gram68
private theorem box27768_11_gram64_checked : box27768_11_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram64_run box27768_11_gram64_left_eq box27768_11_gram64_right_eq box27768_11_gram65_checked box27768_11_gram68_checked

def box27768_11_gram58 : Tree 12 := .split 5 0xa08373a27642a3213250 1 2 (41614309046434) box27768_11_gram59 box27768_11_gram64
private theorem box27768_11_gram58_checked : box27768_11_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram58_run box27768_11_gram58_left_eq box27768_11_gram58_right_eq box27768_11_gram59_checked box27768_11_gram64_checked

private def box27768_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram57_right.bind (run row27768Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27768_11_gram71_run0 : Option (Grid 12) := box27768_11_gram71_run0Rows.map Grid.ofRows
private theorem box27768_11_gram71_run0_eq : (box27768_11_gram57_right.bind (run row27768Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310)) = box27768_11_gram71_run0 := by decide +kernel

private def box27768_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram71_run0.bind (run row27768Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053))).map Grid.toRows)
private def box27768_11_gram71_run32 : Option (Grid 12) := box27768_11_gram71_run32Rows.map Grid.ofRows
private theorem box27768_11_gram71_run32_eq : (box27768_11_gram71_run0.bind (run row27768Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053)) = box27768_11_gram71_run32 := by decide +kernel

private def box27768_11_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram71_run32.bind (run row27768Orientation.signs 9 0x503153909540509390539051405153414031))).map Grid.toRows)
private def box27768_11_gram71_run64 : Option (Grid 12) := box27768_11_gram71_run64Rows.map Grid.ofRows
private theorem box27768_11_gram71_run64_eq : (box27768_11_gram71_run32.bind (run row27768Orientation.signs 9 0x503153909540509390539051405153414031)) = box27768_11_gram71_run64 := by decide +kernel

private theorem box27768_11_gram71_run : box27768_11_gram57_right.bind (run row27768Orientation.signs 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310) = box27768_11_gram71_run64 :=
  run_from_eq row27768Orientation.signs 32 41 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310 box27768_11_gram71_run0_eq (run_from_eq row27768Orientation.signs 32 9 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053 box27768_11_gram71_run32_eq (box27768_11_gram71_run64_eq))

def box27768_11_gram71 : Tree 12 := .close 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310
private theorem box27768_11_gram71_checked : box27768_11_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram71_run (by decide +kernel)

def box27768_11_gram57 : Tree 12 := .split 1 0xa271 0 5 (141247229609602) box27768_11_gram58 box27768_11_gram71
theorem box27768_11_gram57_checked : box27768_11_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram57_run box27768_11_gram57_left_eq box27768_11_gram57_right_eq box27768_11_gram58_checked box27768_11_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
