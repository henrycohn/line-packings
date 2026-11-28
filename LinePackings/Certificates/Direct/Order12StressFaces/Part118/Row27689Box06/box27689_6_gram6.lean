module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

/-! # Gram checks for row 27689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_6_gram6_run : box27689_6_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram5_left

private def box27689_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram5_left 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27689_6_gram6_left : Option (Grid 12) := box27689_6_gram6_leftRows.map Grid.ofRows
private theorem box27689_6_gram6_left_eq : splitChild? row27689Orientation.signs box27689_6_gram5_left 0 0 3 7 (69984104083915) false = box27689_6_gram6_left := by decide +kernel

private def box27689_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram5_left 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27689_6_gram6_right : Option (Grid 12) := box27689_6_gram6_rightRows.map Grid.ofRows
private theorem box27689_6_gram6_right_eq : splitChild? row27689Orientation.signs box27689_6_gram5_left 0 0 3 7 (69984104083915) true = box27689_6_gram6_right := by decide +kernel

private def box27689_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3))).map Grid.toRows)
private def box27689_6_gram7_run0 : Option (Grid 12) := box27689_6_gram7_run0Rows.map Grid.ofRows
private theorem box27689_6_gram7_run0_eq : (box27689_6_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3)) = box27689_6_gram7_run0 := by decide +kernel

private theorem box27689_6_gram7_run : box27689_6_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3) = box27689_6_gram7_run0 :=
  box27689_6_gram7_run0_eq

private def box27689_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram7_run0 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27689_6_gram7_left : Option (Grid 12) := box27689_6_gram7_leftRows.map Grid.ofRows
private theorem box27689_6_gram7_left_eq : splitChild? row27689Orientation.signs box27689_6_gram7_run0 0 0 1 7 (-89930292986378) false = box27689_6_gram7_left := by decide +kernel

private def box27689_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram7_run0 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27689_6_gram7_right : Option (Grid 12) := box27689_6_gram7_rightRows.map Grid.ofRows
private theorem box27689_6_gram7_right_eq : splitChild? row27689Orientation.signs box27689_6_gram7_run0 0 0 1 7 (-89930292986378) true = box27689_6_gram7_right := by decide +kernel

private def box27689_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671))).map Grid.toRows)
private def box27689_6_gram8_run0 : Option (Grid 12) := box27689_6_gram8_run0Rows.map Grid.ofRows
private theorem box27689_6_gram8_run0_eq : (box27689_6_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671)) = box27689_6_gram8_run0 := by decide +kernel

private theorem box27689_6_gram8_run : box27689_6_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671) = box27689_6_gram8_run0 :=
  box27689_6_gram8_run0_eq

private def box27689_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram8_run0 0 0 3 7 (47252465683394) false).map Grid.toRows)
private def box27689_6_gram8_left : Option (Grid 12) := box27689_6_gram8_leftRows.map Grid.ofRows
private theorem box27689_6_gram8_left_eq : splitChild? row27689Orientation.signs box27689_6_gram8_run0 0 0 3 7 (47252465683394) false = box27689_6_gram8_left := by decide +kernel

private def box27689_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram8_run0 0 0 3 7 (47252465683394) true).map Grid.toRows)
private def box27689_6_gram8_right : Option (Grid 12) := box27689_6_gram8_rightRows.map Grid.ofRows
private theorem box27689_6_gram8_right_eq : splitChild? row27689Orientation.signs box27689_6_gram8_run0 0 0 3 7 (47252465683394) true = box27689_6_gram8_right := by decide +kernel

private def box27689_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram8_left.bind (run row27689Orientation.signs 9 0x734143b9b471b174b49343b9b387b4934371))).map Grid.toRows)
private def box27689_6_gram9_run0 : Option (Grid 12) := box27689_6_gram9_run0Rows.map Grid.ofRows
private theorem box27689_6_gram9_run0_eq : (box27689_6_gram8_left.bind (run row27689Orientation.signs 9 0x734143b9b471b174b49343b9b387b4934371)) = box27689_6_gram9_run0 := by decide +kernel

private theorem box27689_6_gram9_run : box27689_6_gram8_left.bind (run row27689Orientation.signs 9 0x734143b9b471b174b49343b9b387b4934371) = box27689_6_gram9_run0 :=
  box27689_6_gram9_run0_eq

def box27689_6_gram9 : Tree 12 := .close 9 0x734143b9b471b174b49343b9b387b4934371
private theorem box27689_6_gram9_checked : box27689_6_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram9_run (by decide +kernel)

private def box27689_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram8_right.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a45354715371735143517051543170315031403143a7a38761a5a685437575a38573a453547153717351543185a743a7a47575a3a45354715371a387a17597b4957475a350735371437170517531))).map Grid.toRows)
private def box27689_6_gram10_run0 : Option (Grid 12) := box27689_6_gram10_run0Rows.map Grid.ofRows
private theorem box27689_6_gram10_run0_eq : (box27689_6_gram8_right.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a45354715371735143517051543170315031403143a7a38761a5a685437575a38573a453547153717351543185a743a7a47575a3a45354715371a387a17597b4957475a350735371437170517531)) = box27689_6_gram10_run0 := by decide +kernel

private def box27689_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram10_run0.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a453547153717351435170515431))).map Grid.toRows)
private def box27689_6_gram10_run32 : Option (Grid 12) := box27689_6_gram10_run32Rows.map Grid.ofRows
private theorem box27689_6_gram10_run32_eq : (box27689_6_gram10_run0.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a453547153717351435170515431)) = box27689_6_gram10_run32 := by decide +kernel

private def box27689_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram10_run32.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475))).map Grid.toRows)
private def box27689_6_gram10_run64 : Option (Grid 12) := box27689_6_gram10_run64Rows.map Grid.ofRows
private theorem box27689_6_gram10_run64_eq : (box27689_6_gram10_run32.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475)) = box27689_6_gram10_run64 := by decide +kernel

private def box27689_6_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram10_run64.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b49032709740))).map Grid.toRows)
private def box27689_6_gram10_run96 : Option (Grid 12) := box27689_6_gram10_run96Rows.map Grid.ofRows
private theorem box27689_6_gram10_run96_eq : (box27689_6_gram10_run64.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b49032709740)) = box27689_6_gram10_run96 := by decide +kernel

private def box27689_6_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram10_run96.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a7))).map Grid.toRows)
private def box27689_6_gram10_run128 : Option (Grid 12) := box27689_6_gram10_run128Rows.map Grid.ofRows
private theorem box27689_6_gram10_run128_eq : (box27689_6_gram10_run96.bind (run row27689Orientation.signs 32 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a7)) = box27689_6_gram10_run128 := by decide +kernel

private def box27689_6_gram10_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram10_run128.bind (run row27689Orientation.signs 5 0x52b6b576b27675a3b573))).map Grid.toRows)
private def box27689_6_gram10_run160 : Option (Grid 12) := box27689_6_gram10_run160Rows.map Grid.ofRows
private theorem box27689_6_gram10_run160_eq : (box27689_6_gram10_run128.bind (run row27689Orientation.signs 5 0x52b6b576b27675a3b573)) = box27689_6_gram10_run160 := by decide +kernel

private theorem box27689_6_gram10_run : box27689_6_gram8_right.bind (run row27689Orientation.signs 165 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a45354715371735143517051543170315031403143a7a38761a5a685437575a38573a453547153717351543185a743a7a47575a3a45354715371a387a17597b4957475a350735371437170517531) = box27689_6_gram10_run160 :=
  run_from_eq row27689Orientation.signs 32 133 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a45354715371735143517051543170315031403143a7a38761a5a685437575a38573a453547153717351543185a743a7a47575a3a45354715371a387a17597b4957475a350735371437170517531 box27689_6_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 101 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a453547153717351435170515431 box27689_6_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 69 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475 box27689_6_gram10_run64_eq (run_from_eq row27689Orientation.signs 32 37 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b49032709740 box27689_6_gram10_run96_eq (run_from_eq row27689Orientation.signs 32 5 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a7 box27689_6_gram10_run128_eq (box27689_6_gram10_run160_eq)))))

def box27689_6_gram10 : Tree 12 := .close 165 0x52b6b576b27675a3b573b273527376537632b78153717351327063b9a3b832b7b3979685b375b174705475a386b1b781967154715371b2617351543170314031b49098409740954085a743a7b097a387b586618584754375b174705475a3b083ba739873b57395738573817321738073a453805386b15471537173515431703150314031b4903270974085a743a7b097b387a38761854375b174705475a3b08385738173a453805386b15471537173514351543170314031b490974085a743a7b097b387a3876185a475705475a3b193b083857391738173a453805391435471537173514351543170314031974085a743a7b387a38775a3b4938073a45354715371735143517051543170315031403143a7a38761a5a685437575a38573a453547153717351543185a743a7a47575a3a45354715371a387a17597b4957475a350735371437170517531
private theorem box27689_6_gram10_checked : box27689_6_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram10_run (by decide +kernel)

def box27689_6_gram8 : Tree 12 := .split 2 0xb1878671 3 7 (47252465683394) box27689_6_gram9 box27689_6_gram10
private theorem box27689_6_gram8_checked : box27689_6_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram8_run box27689_6_gram8_left_eq box27689_6_gram8_right_eq box27689_6_gram9_checked box27689_6_gram10_checked

private def box27689_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram7_right.bind (run row27689Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27689_6_gram11_run0 : Option (Grid 12) := box27689_6_gram11_run0Rows.map Grid.ofRows
private theorem box27689_6_gram11_run0_eq : (box27689_6_gram7_right.bind (run row27689Orientation.signs 1 0x9541)) = box27689_6_gram11_run0 := by decide +kernel

private theorem box27689_6_gram11_run : box27689_6_gram7_right.bind (run row27689Orientation.signs 1 0x9541) = box27689_6_gram11_run0 :=
  box27689_6_gram11_run0_eq

private def box27689_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram11_run0 0 0 3 7 (47252465683394) false).map Grid.toRows)
private def box27689_6_gram11_left : Option (Grid 12) := box27689_6_gram11_leftRows.map Grid.ofRows
private theorem box27689_6_gram11_left_eq : splitChild? row27689Orientation.signs box27689_6_gram11_run0 0 0 3 7 (47252465683394) false = box27689_6_gram11_left := by decide +kernel

private def box27689_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram11_run0 0 0 3 7 (47252465683394) true).map Grid.toRows)
private def box27689_6_gram11_right : Option (Grid 12) := box27689_6_gram11_rightRows.map Grid.ofRows
private theorem box27689_6_gram11_right_eq : splitChild? row27689Orientation.signs box27689_6_gram11_run0 0 0 3 7 (47252465683394) true = box27689_6_gram11_right := by decide +kernel

private def box27689_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram11_left.bind (run row27689Orientation.signs 32 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043b5715471534154314031b49043b9b387b17575a3b083b781b571a3b8b175b394b574b174b490b083ba73904354714031327043b9b38775a3b493807343717031))).map Grid.toRows)
private def box27689_6_gram12_run0 : Option (Grid 12) := box27689_6_gram12_run0Rows.map Grid.ofRows
private theorem box27689_6_gram12_run0_eq : (box27689_6_gram11_left.bind (run row27689Orientation.signs 32 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043b5715471534154314031b49043b9b387b17575a3b083b781b571a3b8b175b394b574b174b490b083ba73904354714031327043b9b38775a3b493807343717031)) = box27689_6_gram12_run0 := by decide +kernel

private def box27689_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram12_run0.bind (run row27689Orientation.signs 32 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043))).map Grid.toRows)
private def box27689_6_gram12_run32 : Option (Grid 12) := box27689_6_gram12_run32Rows.map Grid.ofRows
private theorem box27689_6_gram12_run32_eq : (box27689_6_gram12_run0.bind (run row27689Orientation.signs 32 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043)) = box27689_6_gram12_run32 := by decide +kernel

private def box27689_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram12_run32.bind (run row27689Orientation.signs 17 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b571734153414031))).map Grid.toRows)
private def box27689_6_gram12_run64 : Option (Grid 12) := box27689_6_gram12_run64Rows.map Grid.ofRows
private theorem box27689_6_gram12_run64_eq : (box27689_6_gram12_run32.bind (run row27689Orientation.signs 17 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b571734153414031)) = box27689_6_gram12_run64 := by decide +kernel

private theorem box27689_6_gram12_run : box27689_6_gram11_left.bind (run row27689Orientation.signs 81 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043b5715471534154314031b49043b9b387b17575a3b083b781b571a3b8b175b394b574b174b490b083ba73904354714031327043b9b38775a3b493807343717031) = box27689_6_gram12_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043b5715471534154314031b49043b9b387b17575a3b083b781b571a3b8b175b394b574b174b490b083ba73904354714031327043b9b38775a3b493807343717031 box27689_6_gram12_run0_eq (run_from_eq row27689Orientation.signs 32 17 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043 box27689_6_gram12_run32_eq (box27689_6_gram12_run64_eq))

def box27689_6_gram12 : Tree 12 := .close 81 0x52b6b2655273b562b571b240324042b7b265b17475a3b0835273b57173415341403142b0b490327043b9b38752b6b175b26570b4b072b781b571547152b6b175b26570b4b394b17475a3b0835273b5715341b490a3b852b6b394b17475a3b0839043b5715471534154314031b49043b9b387b17575a3b083b781b571a3b8b175b394b574b174b490b083ba73904354714031327043b9b38775a3b493807343717031
private theorem box27689_6_gram12_checked : box27689_6_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram12_run (by decide +kernel)

private def box27689_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram11_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_6_gram13_run0 : Option (Grid 12) := box27689_6_gram13_run0Rows.map Grid.ofRows
private theorem box27689_6_gram13_run0_eq : (box27689_6_gram11_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_6_gram13_run0 := by decide +kernel

private theorem box27689_6_gram13_run : box27689_6_gram11_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_6_gram13_run0 :=
  box27689_6_gram13_run0_eq

private def box27689_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram13_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27689_6_gram13_left : Option (Grid 12) := box27689_6_gram13_leftRows.map Grid.ofRows
private theorem box27689_6_gram13_left_eq : splitChild? row27689Orientation.signs box27689_6_gram13_run0 0 0 1 7 (-78285928836312) false = box27689_6_gram13_left := by decide +kernel

private def box27689_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram13_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27689_6_gram13_right : Option (Grid 12) := box27689_6_gram13_rightRows.map Grid.ofRows
private theorem box27689_6_gram13_right_eq : splitChild? row27689Orientation.signs box27689_6_gram13_run0 0 0 1 7 (-78285928836312) true = box27689_6_gram13_right := by decide +kernel

private def box27689_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram13_left.bind (run row27689Orientation.signs 17 0x75a3503140318571a47184715371a18797b475a38173507386715371437182717031))).map Grid.toRows)
private def box27689_6_gram14_run0 : Option (Grid 12) := box27689_6_gram14_run0Rows.map Grid.ofRows
private theorem box27689_6_gram14_run0_eq : (box27689_6_gram13_left.bind (run row27689Orientation.signs 17 0x75a3503140318571a47184715371a18797b475a38173507386715371437182717031)) = box27689_6_gram14_run0 := by decide +kernel

private theorem box27689_6_gram14_run : box27689_6_gram13_left.bind (run row27689Orientation.signs 17 0x75a3503140318571a47184715371a18797b475a38173507386715371437182717031) = box27689_6_gram14_run0 :=
  box27689_6_gram14_run0_eq

private def box27689_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram14_run0 0 0 3 7 (58618284883654) false).map Grid.toRows)
private def box27689_6_gram14_left : Option (Grid 12) := box27689_6_gram14_leftRows.map Grid.ofRows
private theorem box27689_6_gram14_left_eq : splitChild? row27689Orientation.signs box27689_6_gram14_run0 0 0 3 7 (58618284883654) false = box27689_6_gram14_left := by decide +kernel

private def box27689_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram14_run0 0 0 3 7 (58618284883654) true).map Grid.toRows)
private def box27689_6_gram14_right : Option (Grid 12) := box27689_6_gram14_rightRows.map Grid.ofRows
private theorem box27689_6_gram14_right_eq : splitChild? row27689Orientation.signs box27689_6_gram14_run0 0 0 3 7 (58618284883654) true = box27689_6_gram14_right := by decide +kernel

private def box27689_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram14_left.bind (run row27689Orientation.signs 27 0x71527532213032b7b39752b6b265b5745471b490974052b675a3b083b573b2735273904353714031327043a7b387a387807343717031))).map Grid.toRows)
private def box27689_6_gram15_run0 : Option (Grid 12) := box27689_6_gram15_run0Rows.map Grid.ofRows
private theorem box27689_6_gram15_run0_eq : (box27689_6_gram14_left.bind (run row27689Orientation.signs 27 0x71527532213032b7b39752b6b265b5745471b490974052b675a3b083b573b2735273904353714031327043a7b387a387807343717031)) = box27689_6_gram15_run0 := by decide +kernel

private theorem box27689_6_gram15_run : box27689_6_gram14_left.bind (run row27689Orientation.signs 27 0x71527532213032b7b39752b6b265b5745471b490974052b675a3b083b573b2735273904353714031327043a7b387a387807343717031) = box27689_6_gram15_run0 :=
  box27689_6_gram15_run0_eq

def box27689_6_gram15 : Tree 12 := .close 27 0x71527532213032b7b39752b6b265b5745471b490974052b675a3b083b573b2735273904353714031327043a7b387a387807343717031
private theorem box27689_6_gram15_checked : box27689_6_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram15_run (by decide +kernel)

private def box27689_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram14_right.bind (run row27689Orientation.signs 32 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573827321738073a45391438571a471847154715371705154315031403132709840974043a7b387a387a187648575a3b49385738173807354715371705175317031))).map Grid.toRows)
private def box27689_6_gram16_run0 : Option (Grid 12) := box27689_6_gram16_run0Rows.map Grid.ofRows
private theorem box27689_6_gram16_run0_eq : (box27689_6_gram14_right.bind (run row27689Orientation.signs 32 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573827321738073a45391438571a471847154715371705154315031403132709840974043a7b387a387a187648575a3b49385738173807354715371705175317031)) = box27689_6_gram16_run0 := by decide +kernel

private def box27689_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram16_run0.bind (run row27689Orientation.signs 32 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573))).map Grid.toRows)
private def box27689_6_gram16_run32 : Option (Grid 12) := box27689_6_gram16_run32Rows.map Grid.ofRows
private theorem box27689_6_gram16_run32_eq : (box27689_6_gram16_run0.bind (run row27689Orientation.signs 32 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573)) = box27689_6_gram16_run32 := by decide +kernel

private def box27689_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram16_run32.bind (run row27689Orientation.signs 9 0x70627052605276b1603163b996b7b397b197))).map Grid.toRows)
private def box27689_6_gram16_run64 : Option (Grid 12) := box27689_6_gram16_run64Rows.map Grid.ofRows
private theorem box27689_6_gram16_run64_eq : (box27689_6_gram16_run32.bind (run row27689Orientation.signs 9 0x70627052605276b1603163b996b7b397b197)) = box27689_6_gram16_run64 := by decide +kernel

private theorem box27689_6_gram16_run : box27689_6_gram14_right.bind (run row27689Orientation.signs 73 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573827321738073a45391438571a471847154715371705154315031403132709840974043a7b387a387a187648575a3b49385738173807354715371705175317031) = box27689_6_gram16_run64 :=
  run_from_eq row27689Orientation.signs 32 41 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573827321738073a45391438571a471847154715371705154315031403132709840974043a7b387a387a187648575a3b49385738173807354715371705175317031 box27689_6_gram16_run0_eq (run_from_eq row27689Orientation.signs 32 9 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573 box27689_6_gram16_run32_eq (box27689_6_gram16_run64_eq))

def box27689_6_gram16 : Tree 12 := .close 73 0x70627052605276b1603163b996b7b397b19752b6b1769675b3756175b58475a3957385735273b28196718571547153717621b49032709740954084a7b1976185b175b075618475a3b193b08390839873b573827321738073a45391438571a471847154715371705154315031403132709840974043a7b387a387a187648575a3b49385738173807354715371705175317031
private theorem box27689_6_gram16_checked : box27689_6_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram16_run (by decide +kernel)

def box27689_6_gram14 : Tree 12 := .split 17 0x75a3503140318571a47184715371a18797b475a38173507386715371437182717031 3 7 (58618284883654) box27689_6_gram15 box27689_6_gram16
private theorem box27689_6_gram14_checked : box27689_6_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram14_run box27689_6_gram14_left_eq box27689_6_gram14_right_eq box27689_6_gram15_checked box27689_6_gram16_checked

private def box27689_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram13_right.bind (run row27689Orientation.signs 7 0x75a35371914097b475a340314371))).map Grid.toRows)
private def box27689_6_gram17_run0 : Option (Grid 12) := box27689_6_gram17_run0Rows.map Grid.ofRows
private theorem box27689_6_gram17_run0_eq : (box27689_6_gram13_right.bind (run row27689Orientation.signs 7 0x75a35371914097b475a340314371)) = box27689_6_gram17_run0 := by decide +kernel

private theorem box27689_6_gram17_run : box27689_6_gram13_right.bind (run row27689Orientation.signs 7 0x75a35371914097b475a340314371) = box27689_6_gram17_run0 :=
  box27689_6_gram17_run0_eq

private def box27689_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram17_run0 0 0 3 7 (58618284883654) false).map Grid.toRows)
private def box27689_6_gram17_left : Option (Grid 12) := box27689_6_gram17_leftRows.map Grid.ofRows
private theorem box27689_6_gram17_left_eq : splitChild? row27689Orientation.signs box27689_6_gram17_run0 0 0 3 7 (58618284883654) false = box27689_6_gram17_left := by decide +kernel

private def box27689_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram17_run0 0 0 3 7 (58618284883654) true).map Grid.toRows)
private def box27689_6_gram17_right : Option (Grid 12) := box27689_6_gram17_rightRows.map Grid.ofRows
private theorem box27689_6_gram17_right_eq : splitChild? row27689Orientation.signs box27689_6_gram17_run0 0 0 3 7 (58618284883654) true = box27689_6_gram17_right := by decide +kernel

private def box27689_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram17_left.bind (run row27689Orientation.signs 18 0x7152753252b675a352a3b273a2732173b5713270b387a387b17575a3b193914343717031))).map Grid.toRows)
private def box27689_6_gram18_run0 : Option (Grid 12) := box27689_6_gram18_run0Rows.map Grid.ofRows
private theorem box27689_6_gram18_run0_eq : (box27689_6_gram17_left.bind (run row27689Orientation.signs 18 0x7152753252b675a352a3b273a2732173b5713270b387a387b17575a3b193914343717031)) = box27689_6_gram18_run0 := by decide +kernel

private theorem box27689_6_gram18_run : box27689_6_gram17_left.bind (run row27689Orientation.signs 18 0x7152753252b675a352a3b273a2732173b5713270b387a387b17575a3b193914343717031) = box27689_6_gram18_run0 :=
  box27689_6_gram18_run0_eq

def box27689_6_gram18 : Tree 12 := .close 18 0x7152753252b675a352a3b273a2732173b5713270b387a387b17575a3b193914343717031
private theorem box27689_6_gram18_checked : box27689_6_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram18_run (by decide +kernel)

private def box27689_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram17_right.bind (run row27689Orientation.signs 32 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573b2735273b5628571547153719740914052b6b375b26575a352a3b573b273a27382732173537140313270b387a387a18752b675a3b57381739143537143717031))).map Grid.toRows)
private def box27689_6_gram19_run0 : Option (Grid 12) := box27689_6_gram19_run0Rows.map Grid.ofRows
private theorem box27689_6_gram19_run0_eq : (box27689_6_gram17_right.bind (run row27689Orientation.signs 32 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573b2735273b5628571547153719740914052b6b375b26575a352a3b573b273a27382732173537140313270b387a387a18752b675a3b57381739143537143717031)) = box27689_6_gram19_run0 := by decide +kernel

private def box27689_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram19_run0.bind (run row27689Orientation.signs 19 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573))).map Grid.toRows)
private def box27689_6_gram19_run32 : Option (Grid 12) := box27689_6_gram19_run32Rows.map Grid.ofRows
private theorem box27689_6_gram19_run32_eq : (box27689_6_gram19_run0.bind (run row27689Orientation.signs 19 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573)) = box27689_6_gram19_run32 := by decide +kernel

private theorem box27689_6_gram19_run : box27689_6_gram17_right.bind (run row27689Orientation.signs 51 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573b2735273b5628571547153719740914052b6b375b26575a352a3b573b273a27382732173537140313270b387a387a18752b675a3b57381739143537143717031) = box27689_6_gram19_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573b2735273b5628571547153719740914052b6b375b26575a352a3b573b273a27382732173537140313270b387a387a18752b675a3b57381739143537143717031 box27689_6_gram19_run0_eq (box27689_6_gram19_run32_eq)

def box27689_6_gram19 : Tree 12 := .close 51 0x943243513251923142315321321021b892b732b752b621a58275b175b26575a3b193b5738573b2735273b5628571547153719740914052b6b375b26575a352a3b573b273a27382732173537140313270b387a387a18752b675a3b57381739143537143717031
private theorem box27689_6_gram19_checked : box27689_6_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram19_run (by decide +kernel)

def box27689_6_gram17 : Tree 12 := .split 7 0x75a35371914097b475a340314371 3 7 (58618284883654) box27689_6_gram18 box27689_6_gram19
private theorem box27689_6_gram17_checked : box27689_6_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram17_run box27689_6_gram17_left_eq box27689_6_gram17_right_eq box27689_6_gram18_checked box27689_6_gram19_checked

def box27689_6_gram13 : Tree 12 := .split 1 0xa387 1 7 (-78285928836312) box27689_6_gram14 box27689_6_gram17
private theorem box27689_6_gram13_checked : box27689_6_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram13_run box27689_6_gram13_left_eq box27689_6_gram13_right_eq box27689_6_gram14_checked box27689_6_gram17_checked

def box27689_6_gram11 : Tree 12 := .split 1 0x9541 3 7 (47252465683394) box27689_6_gram12 box27689_6_gram13
private theorem box27689_6_gram11_checked : box27689_6_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram11_run box27689_6_gram11_left_eq box27689_6_gram11_right_eq box27689_6_gram12_checked box27689_6_gram13_checked

def box27689_6_gram7 : Tree 12 := .split 4 0x43755471b38775a3 1 7 (-89930292986378) box27689_6_gram8 box27689_6_gram11
private theorem box27689_6_gram7_checked : box27689_6_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram7_run box27689_6_gram7_left_eq box27689_6_gram7_right_eq box27689_6_gram8_checked box27689_6_gram11_checked

private theorem box27689_6_gram20_run : box27689_6_gram6_right.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram6_right :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram6_right

private def box27689_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram6_right 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27689_6_gram20_left : Option (Grid 12) := box27689_6_gram20_leftRows.map Grid.ofRows
private theorem box27689_6_gram20_left_eq : splitChild? row27689Orientation.signs box27689_6_gram6_right 0 0 1 7 (-89930292986378) false = box27689_6_gram20_left := by decide +kernel

private def box27689_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram6_right 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27689_6_gram20_right : Option (Grid 12) := box27689_6_gram20_rightRows.map Grid.ofRows
private theorem box27689_6_gram20_right_eq : splitChild? row27689Orientation.signs box27689_6_gram6_right 0 0 1 7 (-89930292986378) true = box27689_6_gram20_right := by decide +kernel

private def box27689_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram20_left.bind (run row27689Orientation.signs 8 0xa37575a3753175212130a38752a33271))).map Grid.toRows)
private def box27689_6_gram21_run0 : Option (Grid 12) := box27689_6_gram21_run0Rows.map Grid.ofRows
private theorem box27689_6_gram21_run0_eq : (box27689_6_gram20_left.bind (run row27689Orientation.signs 8 0xa37575a3753175212130a38752a33271)) = box27689_6_gram21_run0 := by decide +kernel

private theorem box27689_6_gram21_run : box27689_6_gram20_left.bind (run row27689Orientation.signs 8 0xa37575a3753175212130a38752a33271) = box27689_6_gram21_run0 :=
  box27689_6_gram21_run0_eq

def box27689_6_gram21 : Tree 12 := .close 8 0xa37575a3753175212130a38752a33271
private theorem box27689_6_gram21_checked : box27689_6_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram21_run (by decide +kernel)

private def box27689_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram20_right.bind (run row27689Orientation.signs 2 0x75a1a187))).map Grid.toRows)
private def box27689_6_gram22_run0 : Option (Grid 12) := box27689_6_gram22_run0Rows.map Grid.ofRows
private theorem box27689_6_gram22_run0_eq : (box27689_6_gram20_right.bind (run row27689Orientation.signs 2 0x75a1a187)) = box27689_6_gram22_run0 := by decide +kernel

private theorem box27689_6_gram22_run : box27689_6_gram20_right.bind (run row27689Orientation.signs 2 0x75a1a187) = box27689_6_gram22_run0 :=
  box27689_6_gram22_run0_eq

private def box27689_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram22_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27689_6_gram22_left : Option (Grid 12) := box27689_6_gram22_leftRows.map Grid.ofRows
private theorem box27689_6_gram22_left_eq : splitChild? row27689Orientation.signs box27689_6_gram22_run0 0 0 3 7 (92715742484436) false = box27689_6_gram22_left := by decide +kernel

private def box27689_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram22_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27689_6_gram22_right : Option (Grid 12) := box27689_6_gram22_rightRows.map Grid.ofRows
private theorem box27689_6_gram22_right_eq : splitChild? row27689Orientation.signs box27689_6_gram22_run0 0 0 3 7 (92715742484436) true = box27689_6_gram22_right := by decide +kernel

private def box27689_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram22_left.bind (run row27689Orientation.signs 4 0x50735371a38775a3))).map Grid.toRows)
private def box27689_6_gram23_run0 : Option (Grid 12) := box27689_6_gram23_run0Rows.map Grid.ofRows
private theorem box27689_6_gram23_run0_eq : (box27689_6_gram22_left.bind (run row27689Orientation.signs 4 0x50735371a38775a3)) = box27689_6_gram23_run0 := by decide +kernel

private theorem box27689_6_gram23_run : box27689_6_gram22_left.bind (run row27689Orientation.signs 4 0x50735371a38775a3) = box27689_6_gram23_run0 :=
  box27689_6_gram23_run0_eq

private def box27689_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram23_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27689_6_gram23_left : Option (Grid 12) := box27689_6_gram23_leftRows.map Grid.ofRows
private theorem box27689_6_gram23_left_eq : splitChild? row27689Orientation.signs box27689_6_gram23_run0 0 0 1 7 (-78285928836312) false = box27689_6_gram23_left := by decide +kernel

private def box27689_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram23_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27689_6_gram23_right : Option (Grid 12) := box27689_6_gram23_rightRows.map Grid.ofRows
private theorem box27689_6_gram23_right_eq : splitChild? row27689Orientation.signs box27689_6_gram23_run0 0 0 1 7 (-78285928836312) true = box27689_6_gram23_right := by decide +kernel

private def box27689_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram23_left.bind (run row27689Orientation.signs 3 0xa37575a37531))).map Grid.toRows)
private def box27689_6_gram24_run0 : Option (Grid 12) := box27689_6_gram24_run0Rows.map Grid.ofRows
private theorem box27689_6_gram24_run0_eq : (box27689_6_gram23_left.bind (run row27689Orientation.signs 3 0xa37575a37531)) = box27689_6_gram24_run0 := by decide +kernel

private theorem box27689_6_gram24_run : box27689_6_gram23_left.bind (run row27689Orientation.signs 3 0xa37575a37531) = box27689_6_gram24_run0 :=
  box27689_6_gram24_run0_eq

def box27689_6_gram24 : Tree 12 := .close 3 0xa37575a37531
private theorem box27689_6_gram24_checked : box27689_6_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram24_run (by decide +kernel)

private def box27689_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram23_right.bind (run row27689Orientation.signs 7 0x70515031b37575a3537175a37031))).map Grid.toRows)
private def box27689_6_gram25_run0 : Option (Grid 12) := box27689_6_gram25_run0Rows.map Grid.ofRows
private theorem box27689_6_gram25_run0_eq : (box27689_6_gram23_right.bind (run row27689Orientation.signs 7 0x70515031b37575a3537175a37031)) = box27689_6_gram25_run0 := by decide +kernel

private theorem box27689_6_gram25_run : box27689_6_gram23_right.bind (run row27689Orientation.signs 7 0x70515031b37575a3537175a37031) = box27689_6_gram25_run0 :=
  box27689_6_gram25_run0_eq

private def box27689_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram25_run0 0 0 3 7 (81349923284175) false).map Grid.toRows)
private def box27689_6_gram25_left : Option (Grid 12) := box27689_6_gram25_leftRows.map Grid.ofRows
private theorem box27689_6_gram25_left_eq : splitChild? row27689Orientation.signs box27689_6_gram25_run0 0 0 3 7 (81349923284175) false = box27689_6_gram25_left := by decide +kernel

private def box27689_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram25_run0 0 0 3 7 (81349923284175) true).map Grid.toRows)
private def box27689_6_gram25_right : Option (Grid 12) := box27689_6_gram25_rightRows.map Grid.ofRows
private theorem box27689_6_gram25_right_eq : splitChild? row27689Orientation.signs box27689_6_gram25_run0 0 0 3 7 (81349923284175) true = box27689_6_gram25_right := by decide +kernel

private def box27689_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram25_left.bind (run row27689Orientation.signs 19 0x52b6b5735273b562b28152b6b375b17575a3b193b573b2738273527381732173914343713270))).map Grid.toRows)
private def box27689_6_gram26_run0 : Option (Grid 12) := box27689_6_gram26_run0Rows.map Grid.ofRows
private theorem box27689_6_gram26_run0_eq : (box27689_6_gram25_left.bind (run row27689Orientation.signs 19 0x52b6b5735273b562b28152b6b375b17575a3b193b573b2738273527381732173914343713270)) = box27689_6_gram26_run0 := by decide +kernel

private theorem box27689_6_gram26_run : box27689_6_gram25_left.bind (run row27689Orientation.signs 19 0x52b6b5735273b562b28152b6b375b17575a3b193b573b2738273527381732173914343713270) = box27689_6_gram26_run0 :=
  box27689_6_gram26_run0_eq

def box27689_6_gram26 : Tree 12 := .close 19 0x52b6b5735273b562b28152b6b375b17575a3b193b573b2738273527381732173914343713270
private theorem box27689_6_gram26_checked : box27689_6_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram26_run (by decide +kernel)

private def box27689_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram25_right.bind (run row27689Orientation.signs 2 0x73a57531))).map Grid.toRows)
private def box27689_6_gram27_run0 : Option (Grid 12) := box27689_6_gram27_run0Rows.map Grid.ofRows
private theorem box27689_6_gram27_run0_eq : (box27689_6_gram25_right.bind (run row27689Orientation.signs 2 0x73a57531)) = box27689_6_gram27_run0 := by decide +kernel

private theorem box27689_6_gram27_run : box27689_6_gram25_right.bind (run row27689Orientation.signs 2 0x73a57531) = box27689_6_gram27_run0 :=
  box27689_6_gram27_run0_eq

def box27689_6_gram27 : Tree 12 := .close 2 0x73a57531
private theorem box27689_6_gram27_checked : box27689_6_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram27_run (by decide +kernel)

def box27689_6_gram25 : Tree 12 := .split 7 0x70515031b37575a3537175a37031 3 7 (81349923284175) box27689_6_gram26 box27689_6_gram27
private theorem box27689_6_gram25_checked : box27689_6_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram25_run box27689_6_gram25_left_eq box27689_6_gram25_right_eq box27689_6_gram26_checked box27689_6_gram27_checked

def box27689_6_gram23 : Tree 12 := .split 4 0x50735371a38775a3 1 7 (-78285928836312) box27689_6_gram24 box27689_6_gram25
private theorem box27689_6_gram23_checked : box27689_6_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram23_run box27689_6_gram23_left_eq box27689_6_gram23_right_eq box27689_6_gram24_checked box27689_6_gram25_checked

private def box27689_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram22_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531))).map Grid.toRows)
private def box27689_6_gram28_run0 : Option (Grid 12) := box27689_6_gram28_run0Rows.map Grid.ofRows
private theorem box27689_6_gram28_run0_eq : (box27689_6_gram22_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531)) = box27689_6_gram28_run0 := by decide +kernel

private theorem box27689_6_gram28_run : box27689_6_gram22_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531) = box27689_6_gram28_run0 :=
  box27689_6_gram28_run0_eq

def box27689_6_gram28 : Tree 12 := .close 4 0xa37575a3a3877531
private theorem box27689_6_gram28_checked : box27689_6_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram28_run (by decide +kernel)

def box27689_6_gram22 : Tree 12 := .split 2 0x75a1a187 3 7 (92715742484436) box27689_6_gram23 box27689_6_gram28
private theorem box27689_6_gram22_checked : box27689_6_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram22_run box27689_6_gram22_left_eq box27689_6_gram22_right_eq box27689_6_gram23_checked box27689_6_gram28_checked

def box27689_6_gram20 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27689_6_gram21 box27689_6_gram22
private theorem box27689_6_gram20_checked : box27689_6_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram20_run box27689_6_gram20_left_eq box27689_6_gram20_right_eq box27689_6_gram21_checked box27689_6_gram22_checked

def box27689_6_gram6 : Tree 12 := .split 0 0x0 3 7 (69984104083915) box27689_6_gram7 box27689_6_gram20
theorem box27689_6_gram6_checked : box27689_6_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram6_run box27689_6_gram6_left_eq box27689_6_gram6_right_eq box27689_6_gram7_checked box27689_6_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
