module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

/-! # Gram checks for row 27689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_5_gram6_run : box27689_5_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_5_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_5_gram5_left

private def box27689_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram5_left 0 0 3 7 (69132184190016) false).map Grid.toRows)
private def box27689_5_gram6_left : Option (Grid 12) := box27689_5_gram6_leftRows.map Grid.ofRows
private theorem box27689_5_gram6_left_eq : splitChild? row27689Orientation.signs box27689_5_gram5_left 0 0 3 7 (69132184190016) false = box27689_5_gram6_left := by decide +kernel

private def box27689_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram5_left 0 0 3 7 (69132184190016) true).map Grid.toRows)
private def box27689_5_gram6_right : Option (Grid 12) := box27689_5_gram6_rightRows.map Grid.ofRows
private theorem box27689_5_gram6_right_eq : splitChild? row27689Orientation.signs box27689_5_gram5_left 0 0 3 7 (69132184190016) true = box27689_5_gram6_right := by decide +kernel

private def box27689_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3))).map Grid.toRows)
private def box27689_5_gram7_run0 : Option (Grid 12) := box27689_5_gram7_run0Rows.map Grid.ofRows
private theorem box27689_5_gram7_run0_eq : (box27689_5_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3)) = box27689_5_gram7_run0 := by decide +kernel

private theorem box27689_5_gram7_run : box27689_5_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3) = box27689_5_gram7_run0 :=
  box27689_5_gram7_run0_eq

private def box27689_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram7_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27689_5_gram7_left : Option (Grid 12) := box27689_5_gram7_leftRows.map Grid.ofRows
private theorem box27689_5_gram7_left_eq : splitChild? row27689Orientation.signs box27689_5_gram7_run0 0 0 1 7 (-89116408366095) false = box27689_5_gram7_left := by decide +kernel

private def box27689_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram7_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27689_5_gram7_right : Option (Grid 12) := box27689_5_gram7_rightRows.map Grid.ofRows
private theorem box27689_5_gram7_right_eq : splitChild? row27689Orientation.signs box27689_5_gram7_run0 0 0 1 7 (-89116408366095) true = box27689_5_gram7_right := by decide +kernel

private def box27689_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671))).map Grid.toRows)
private def box27689_5_gram8_run0 : Option (Grid 12) := box27689_5_gram8_run0Rows.map Grid.ofRows
private theorem box27689_5_gram8_run0_eq : (box27689_5_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671)) = box27689_5_gram8_run0 := by decide +kernel

private theorem box27689_5_gram8_run : box27689_5_gram7_left.bind (run row27689Orientation.signs 2 0xb1878671) = box27689_5_gram8_run0 :=
  box27689_5_gram8_run0_eq

private def box27689_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram8_run0 0 0 3 7 (46320131791667) false).map Grid.toRows)
private def box27689_5_gram8_left : Option (Grid 12) := box27689_5_gram8_leftRows.map Grid.ofRows
private theorem box27689_5_gram8_left_eq : splitChild? row27689Orientation.signs box27689_5_gram8_run0 0 0 3 7 (46320131791667) false = box27689_5_gram8_left := by decide +kernel

private def box27689_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram8_run0 0 0 3 7 (46320131791667) true).map Grid.toRows)
private def box27689_5_gram8_right : Option (Grid 12) := box27689_5_gram8_rightRows.map Grid.ofRows
private theorem box27689_5_gram8_right_eq : splitChild? row27689Orientation.signs box27689_5_gram8_run0 0 0 3 7 (46320131791667) true = box27689_5_gram8_right := by decide +kernel

private def box27689_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram8_left.bind (run row27689Orientation.signs 10 0x73b8b3979740403143b9b38797b4b49343717031))).map Grid.toRows)
private def box27689_5_gram9_run0 : Option (Grid 12) := box27689_5_gram9_run0Rows.map Grid.ofRows
private theorem box27689_5_gram9_run0_eq : (box27689_5_gram8_left.bind (run row27689Orientation.signs 10 0x73b8b3979740403143b9b38797b4b49343717031)) = box27689_5_gram9_run0 := by decide +kernel

private theorem box27689_5_gram9_run : box27689_5_gram8_left.bind (run row27689Orientation.signs 10 0x73b8b3979740403143b9b38797b4b49343717031) = box27689_5_gram9_run0 :=
  box27689_5_gram9_run0_eq

def box27689_5_gram9 : Tree 12 := .close 10 0x73b8b3979740403143b9b38797b4b49343717031
private theorem box27689_5_gram9_checked : box27689_5_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram9_run (by decide +kernel)

private def box27689_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram8_right.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a38775a3b57385738073a453547153717351435170515431503143a7a387a47575a3547153717351a38775a35371735175a3a387a17597b495745073537175317031))).map Grid.toRows)
private def box27689_5_gram10_run0 : Option (Grid 12) := box27689_5_gram10_run0Rows.map Grid.ofRows
private theorem box27689_5_gram10_run0_eq : (box27689_5_gram8_right.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a38775a3b57385738073a453547153717351435170515431503143a7a387a47575a3547153717351a38775a35371735175a3a387a17597b495745073537175317031)) = box27689_5_gram10_run0 := by decide +kernel

private def box27689_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_run0.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a387))).map Grid.toRows)
private def box27689_5_gram10_run32 : Option (Grid 12) := box27689_5_gram10_run32Rows.map Grid.ofRows
private theorem box27689_5_gram10_run32_eq : (box27689_5_gram10_run0.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a387)) = box27689_5_gram10_run32 := by decide +kernel

private def box27689_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_run32.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053))).map Grid.toRows)
private def box27689_5_gram10_run64 : Option (Grid 12) := box27689_5_gram10_run64Rows.map Grid.ofRows
private theorem box27689_5_gram10_run64_eq : (box27689_5_gram10_run32.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053)) = box27689_5_gram10_run64 := by decide +kernel

private def box27689_5_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_run64.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387))).map Grid.toRows)
private def box27689_5_gram10_run96 : Option (Grid 12) := box27689_5_gram10_run96Rows.map Grid.ofRows
private theorem box27689_5_gram10_run96_eq : (box27689_5_gram10_run64.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387)) = box27689_5_gram10_run96 := by decide +kernel

private def box27689_5_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_run96.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431))).map Grid.toRows)
private def box27689_5_gram10_run128 : Option (Grid 12) := box27689_5_gram10_run128Rows.map Grid.ofRows
private theorem box27689_5_gram10_run128_eq : (box27689_5_gram10_run96.bind (run row27689Orientation.signs 32 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431)) = box27689_5_gram10_run128 := by decide +kernel

private def box27689_5_gram10_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_run128.bind (run row27689Orientation.signs 17 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b7))).map Grid.toRows)
private def box27689_5_gram10_run160 : Option (Grid 12) := box27689_5_gram10_run160Rows.map Grid.ofRows
private theorem box27689_5_gram10_run160_eq : (box27689_5_gram10_run128.bind (run row27689Orientation.signs 17 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b7)) = box27689_5_gram10_run160 := by decide +kernel

private theorem box27689_5_gram10_run : box27689_5_gram8_right.bind (run row27689Orientation.signs 177 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a38775a3b57385738073a453547153717351435170515431503143a7a387a47575a3547153717351a38775a35371735175a3a387a17597b495745073537175317031) = box27689_5_gram10_run160 :=
  run_from_eq row27689Orientation.signs 32 145 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a38775a3b57385738073a453547153717351435170515431503143a7a387a47575a3547153717351a38775a35371735175a3a387a17597b495745073537175317031 box27689_5_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 113 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a387 box27689_5_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 81 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053 box27689_5_gram10_run64_eq (run_from_eq row27689Orientation.signs 32 49 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387 box27689_5_gram10_run96_eq (run_from_eq row27689Orientation.signs 32 17 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431 box27689_5_gram10_run128_eq (box27689_5_gram10_run160_eq)))))

private def box27689_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram10_run160 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27689_5_gram10_left : Option (Grid 12) := box27689_5_gram10_leftRows.map Grid.ofRows
private theorem box27689_5_gram10_left_eq : splitChild? row27689Orientation.signs box27689_5_gram10_run160 0 0 1 7 (-100805217387497) false = box27689_5_gram10_left := by decide +kernel

private def box27689_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram10_run160 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27689_5_gram10_right : Option (Grid 12) := box27689_5_gram10_rightRows.map Grid.ofRows
private theorem box27689_5_gram10_right_eq : splitChild? row27689Orientation.signs box27689_5_gram10_run160 0 0 1 7 (-100805217387497) true = box27689_5_gram10_right := by decide +kernel

private def box27689_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_left.bind (run row27689Orientation.signs 3 0xa57373517531))).map Grid.toRows)
private def box27689_5_gram11_run0 : Option (Grid 12) := box27689_5_gram11_run0Rows.map Grid.ofRows
private theorem box27689_5_gram11_run0_eq : (box27689_5_gram10_left.bind (run row27689Orientation.signs 3 0xa57373517531)) = box27689_5_gram11_run0 := by decide +kernel

private theorem box27689_5_gram11_run : box27689_5_gram10_left.bind (run row27689Orientation.signs 3 0xa57373517531) = box27689_5_gram11_run0 :=
  box27689_5_gram11_run0_eq

def box27689_5_gram11 : Tree 12 := .close 3 0xa57373517531
private theorem box27689_5_gram11_checked : box27689_5_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram11_run (by decide +kernel)

private def box27689_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram10_right.bind (run row27689Orientation.signs 15 0x52b6b576b276527676a375a3a673b573b2735273a6537632537173513270))).map Grid.toRows)
private def box27689_5_gram12_run0 : Option (Grid 12) := box27689_5_gram12_run0Rows.map Grid.ofRows
private theorem box27689_5_gram12_run0_eq : (box27689_5_gram10_right.bind (run row27689Orientation.signs 15 0x52b6b576b276527676a375a3a673b573b2735273a6537632537173513270)) = box27689_5_gram12_run0 := by decide +kernel

private theorem box27689_5_gram12_run : box27689_5_gram10_right.bind (run row27689Orientation.signs 15 0x52b6b576b276527676a375a3a673b573b2735273a6537632537173513270) = box27689_5_gram12_run0 :=
  box27689_5_gram12_run0_eq

def box27689_5_gram12 : Tree 12 := .close 15 0x52b6b576b276527676a375a3a673b573b2735273a6537632537173513270
private theorem box27689_5_gram12_checked : box27689_5_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram12_run (by decide +kernel)

def box27689_5_gram10 : Tree 12 := .split 177 0x63b9a3b8b397b3879685638597547054ba93a9739573a953985397535471a9b895b795b6968575a39683ba7386b1637198409740954085a7a3877685638561858475b174705475a39873b5739573857381738073805386b196715471537173515431703150314031b49085a743a7b097a3876185a475b17475a3b083857381738053914386b15471537173514351543170314031b4909740914085a743a7b097b387a387a47563756175b174705475a3b083805354715371735163514351543170314031b490974085a743a7b097b387a3876185b475a47575a3b0838173a4538053547153717351435170515431703150314031974085a743a7b387a38761a5a685a47575a3a453a15354715371735143517051543170315031403185a743a7a38775a3b57385738073a453547153717351435170515431503143a7a387a47575a3547153717351a38775a35371735175a3a387a17597b495745073537175317031 1 7 (-100805217387497) box27689_5_gram11 box27689_5_gram12
private theorem box27689_5_gram10_checked : box27689_5_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram10_run box27689_5_gram10_left_eq box27689_5_gram10_right_eq box27689_5_gram11_checked box27689_5_gram12_checked

def box27689_5_gram8 : Tree 12 := .split 2 0xb1878671 3 7 (46320131791667) box27689_5_gram9 box27689_5_gram10
private theorem box27689_5_gram8_checked : box27689_5_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram8_run box27689_5_gram8_left_eq box27689_5_gram8_right_eq box27689_5_gram9_checked box27689_5_gram10_checked

private theorem box27689_5_gram13_run : box27689_5_gram7_right.bind (run row27689Orientation.signs 0 0x0) = box27689_5_gram7_right :=
  run_from_zero row27689Orientation.signs 0 box27689_5_gram7_right

private def box27689_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram7_right 0 0 3 7 (46320131791667) false).map Grid.toRows)
private def box27689_5_gram13_left : Option (Grid 12) := box27689_5_gram13_leftRows.map Grid.ofRows
private theorem box27689_5_gram13_left_eq : splitChild? row27689Orientation.signs box27689_5_gram7_right 0 0 3 7 (46320131791667) false = box27689_5_gram13_left := by decide +kernel

private def box27689_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram7_right 0 0 3 7 (46320131791667) true).map Grid.toRows)
private def box27689_5_gram13_right : Option (Grid 12) := box27689_5_gram13_rightRows.map Grid.ofRows
private theorem box27689_5_gram13_right_eq : splitChild? row27689Orientation.signs box27689_5_gram7_right 0 0 3 7 (46320131791667) true = box27689_5_gram13_right := by decide +kernel

private def box27689_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram13_left.bind (run row27689Orientation.signs 32 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9b38752b6b175b26570b475a3b08352738073b781b57154717341a3b8b17570b4b394b574b17475a3b4903270b083ba739043403143b9b387b493807343717031))).map Grid.toRows)
private def box27689_5_gram14_run0 : Option (Grid 12) := box27689_5_gram14_run0Rows.map Grid.ofRows
private theorem box27689_5_gram14_run0_eq : (box27689_5_gram13_left.bind (run row27689Orientation.signs 32 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9b38752b6b175b26570b475a3b08352738073b781b57154717341a3b8b17570b4b394b574b17475a3b4903270b083ba739043403143b9b387b493807343717031)) = box27689_5_gram14_run0 := by decide +kernel

private def box27689_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram14_run0.bind (run row27689Orientation.signs 32 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9))).map Grid.toRows)
private def box27689_5_gram14_run32 : Option (Grid 12) := box27689_5_gram14_run32Rows.map Grid.ofRows
private theorem box27689_5_gram14_run32_eq : (box27689_5_gram14_run0.bind (run row27689Orientation.signs 32 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9)) = box27689_5_gram14_run32 := by decide +kernel

private def box27689_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram14_run32.bind (run row27689Orientation.signs 1 0x5042))).map Grid.toRows)
private def box27689_5_gram14_run64 : Option (Grid 12) := box27689_5_gram14_run64Rows.map Grid.ofRows
private theorem box27689_5_gram14_run64_eq : (box27689_5_gram14_run32.bind (run row27689Orientation.signs 1 0x5042)) = box27689_5_gram14_run64 := by decide +kernel

private theorem box27689_5_gram14_run : box27689_5_gram13_left.bind (run row27689Orientation.signs 65 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9b38752b6b175b26570b475a3b08352738073b781b57154717341a3b8b17570b4b394b574b17475a3b4903270b083ba739043403143b9b387b493807343717031) = box27689_5_gram14_run64 :=
  run_from_eq row27689Orientation.signs 32 33 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9b38752b6b175b26570b475a3b08352738073b781b57154717341a3b8b17570b4b394b574b17475a3b4903270b083ba739043403143b9b387b493807343717031 box27689_5_gram14_run0_eq (run_from_eq row27689Orientation.signs 32 1 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9 box27689_5_gram14_run32_eq (box27689_5_gram14_run64_eq))

def box27689_5_gram14 : Tree 12 := .close 65 0x50425432547153415041423140315021524021305420321043b942b732b721b7b38752b6b265b394b17475a35273b57154717341534150415431b4903270213043b9b38752b6b175b26570b475a3b08352738073b781b57154717341a3b8b17570b4b394b574b17475a3b4903270b083ba739043403143b9b387b493807343717031
private theorem box27689_5_gram14_checked : box27689_5_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram14_run (by decide +kernel)

private def box27689_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram13_right.bind (run row27689Orientation.signs 2 0xa38797b4))).map Grid.toRows)
private def box27689_5_gram15_run0 : Option (Grid 12) := box27689_5_gram15_run0Rows.map Grid.ofRows
private theorem box27689_5_gram15_run0_eq : (box27689_5_gram13_right.bind (run row27689Orientation.signs 2 0xa38797b4)) = box27689_5_gram15_run0 := by decide +kernel

private theorem box27689_5_gram15_run : box27689_5_gram13_right.bind (run row27689Orientation.signs 2 0xa38797b4) = box27689_5_gram15_run0 :=
  box27689_5_gram15_run0_eq

private def box27689_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram15_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27689_5_gram15_left : Option (Grid 12) := box27689_5_gram15_leftRows.map Grid.ofRows
private theorem box27689_5_gram15_left_eq : splitChild? row27689Orientation.signs box27689_5_gram15_run0 0 0 1 7 (-77427599344694) false = box27689_5_gram15_left := by decide +kernel

private def box27689_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram15_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27689_5_gram15_right : Option (Grid 12) := box27689_5_gram15_rightRows.map Grid.ofRows
private theorem box27689_5_gram15_right_eq : splitChild? row27689Orientation.signs box27689_5_gram15_run0 0 0 1 7 (-77427599344694) true = box27689_5_gram15_right := by decide +kernel

private def box27689_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram15_left.bind (run row27689Orientation.signs 6 0x5371403175a3507343717031))).map Grid.toRows)
private def box27689_5_gram16_run0 : Option (Grid 12) := box27689_5_gram16_run0Rows.map Grid.ofRows
private theorem box27689_5_gram16_run0_eq : (box27689_5_gram15_left.bind (run row27689Orientation.signs 6 0x5371403175a3507343717031)) = box27689_5_gram16_run0 := by decide +kernel

private theorem box27689_5_gram16_run : box27689_5_gram15_left.bind (run row27689Orientation.signs 6 0x5371403175a3507343717031) = box27689_5_gram16_run0 :=
  box27689_5_gram16_run0_eq

private def box27689_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram16_run0 0 0 3 7 (57726157990841) false).map Grid.toRows)
private def box27689_5_gram16_left : Option (Grid 12) := box27689_5_gram16_leftRows.map Grid.ofRows
private theorem box27689_5_gram16_left_eq : splitChild? row27689Orientation.signs box27689_5_gram16_run0 0 0 3 7 (57726157990841) false = box27689_5_gram16_left := by decide +kernel

private def box27689_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram16_run0 0 0 3 7 (57726157990841) true).map Grid.toRows)
private def box27689_5_gram16_right : Option (Grid 12) := box27689_5_gram16_rightRows.map Grid.ofRows
private theorem box27689_5_gram16_right_eq : splitChild? row27689Orientation.signs box27689_5_gram16_run0 0 0 3 7 (57726157990841) true = box27689_5_gram16_right := by decide +kernel

private def box27689_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram16_left.bind (run row27689Orientation.signs 12 0x735252b675a3b573b273527353713270b387a38775a37031))).map Grid.toRows)
private def box27689_5_gram17_run0 : Option (Grid 12) := box27689_5_gram17_run0Rows.map Grid.ofRows
private theorem box27689_5_gram17_run0_eq : (box27689_5_gram16_left.bind (run row27689Orientation.signs 12 0x735252b675a3b573b273527353713270b387a38775a37031)) = box27689_5_gram17_run0 := by decide +kernel

private theorem box27689_5_gram17_run : box27689_5_gram16_left.bind (run row27689Orientation.signs 12 0x735252b675a3b573b273527353713270b387a38775a37031) = box27689_5_gram17_run0 :=
  box27689_5_gram17_run0_eq

def box27689_5_gram17 : Tree 12 := .close 12 0x735252b675a3b573b273527353713270b387a38775a37031
private theorem box27689_5_gram17_checked : box27689_5_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram17_run (by decide +kernel)

private def box27689_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram16_right.bind (run row27689Orientation.signs 32 0x52b6b58485735273b281857154715371b490b197b175b07575a3b193b08390839873b573827321738073914384715371705150314031327098409740a38775a381738073537143717031))).map Grid.toRows)
private def box27689_5_gram18_run0 : Option (Grid 12) := box27689_5_gram18_run0Rows.map Grid.ofRows
private theorem box27689_5_gram18_run0_eq : (box27689_5_gram16_right.bind (run row27689Orientation.signs 32 0x52b6b58485735273b281857154715371b490b197b175b07575a3b193b08390839873b573827321738073914384715371705150314031327098409740a38775a381738073537143717031)) = box27689_5_gram18_run0 := by decide +kernel

private def box27689_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram18_run0.bind (run row27689Orientation.signs 5 0x52b6b58485735273b281))).map Grid.toRows)
private def box27689_5_gram18_run32 : Option (Grid 12) := box27689_5_gram18_run32Rows.map Grid.ofRows
private theorem box27689_5_gram18_run32_eq : (box27689_5_gram18_run0.bind (run row27689Orientation.signs 5 0x52b6b58485735273b281)) = box27689_5_gram18_run32 := by decide +kernel

private theorem box27689_5_gram18_run : box27689_5_gram16_right.bind (run row27689Orientation.signs 37 0x52b6b58485735273b281857154715371b490b197b175b07575a3b193b08390839873b573827321738073914384715371705150314031327098409740a38775a381738073537143717031) = box27689_5_gram18_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x52b6b58485735273b281857154715371b490b197b175b07575a3b193b08390839873b573827321738073914384715371705150314031327098409740a38775a381738073537143717031 box27689_5_gram18_run0_eq (box27689_5_gram18_run32_eq)

def box27689_5_gram18 : Tree 12 := .close 37 0x52b6b58485735273b281857154715371b490b197b175b07575a3b193b08390839873b573827321738073914384715371705150314031327098409740a38775a381738073537143717031
private theorem box27689_5_gram18_checked : box27689_5_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram18_run (by decide +kernel)

def box27689_5_gram16 : Tree 12 := .split 6 0x5371403175a3507343717031 3 7 (57726157990841) box27689_5_gram17 box27689_5_gram18
private theorem box27689_5_gram16_checked : box27689_5_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram16_run box27689_5_gram16_left_eq box27689_5_gram16_right_eq box27689_5_gram17_checked box27689_5_gram18_checked

private theorem box27689_5_gram19_run : box27689_5_gram15_right.bind (run row27689Orientation.signs 0 0x0) = box27689_5_gram15_right :=
  run_from_zero row27689Orientation.signs 0 box27689_5_gram15_right

private def box27689_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram15_right 0 0 3 7 (57726157990841) false).map Grid.toRows)
private def box27689_5_gram19_left : Option (Grid 12) := box27689_5_gram19_leftRows.map Grid.ofRows
private theorem box27689_5_gram19_left_eq : splitChild? row27689Orientation.signs box27689_5_gram15_right 0 0 3 7 (57726157990841) false = box27689_5_gram19_left := by decide +kernel

private def box27689_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram15_right 0 0 3 7 (57726157990841) true).map Grid.toRows)
private def box27689_5_gram19_right : Option (Grid 12) := box27689_5_gram19_rightRows.map Grid.ofRows
private theorem box27689_5_gram19_right_eq : splitChild? row27689Orientation.signs box27689_5_gram15_right 0 0 3 7 (57726157990841) true = box27689_5_gram19_right := by decide +kernel

private def box27689_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram19_left.bind (run row27689Orientation.signs 14 0x52b652a3b273a273b5713270b387a387b175b193b573914343717031))).map Grid.toRows)
private def box27689_5_gram20_run0 : Option (Grid 12) := box27689_5_gram20_run0Rows.map Grid.ofRows
private theorem box27689_5_gram20_run0_eq : (box27689_5_gram19_left.bind (run row27689Orientation.signs 14 0x52b652a3b273a273b5713270b387a387b175b193b573914343717031)) = box27689_5_gram20_run0 := by decide +kernel

private theorem box27689_5_gram20_run : box27689_5_gram19_left.bind (run row27689Orientation.signs 14 0x52b652a3b273a273b5713270b387a387b175b193b573914343717031) = box27689_5_gram20_run0 :=
  box27689_5_gram20_run0_eq

def box27689_5_gram20 : Tree 12 := .close 14 0x52b652a3b273a273b5713270b387a387b175b193b573914343717031
private theorem box27689_5_gram20_checked : box27689_5_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram20_run (by decide +kernel)

private def box27689_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram19_right.bind (run row27689Orientation.signs 17 0x7152753252b675a352a3b273a2732173b5713270a387b175b193b573914343717031))).map Grid.toRows)
private def box27689_5_gram21_run0 : Option (Grid 12) := box27689_5_gram21_run0Rows.map Grid.ofRows
private theorem box27689_5_gram21_run0_eq : (box27689_5_gram19_right.bind (run row27689Orientation.signs 17 0x7152753252b675a352a3b273a2732173b5713270a387b175b193b573914343717031)) = box27689_5_gram21_run0 := by decide +kernel

private theorem box27689_5_gram21_run : box27689_5_gram19_right.bind (run row27689Orientation.signs 17 0x7152753252b675a352a3b273a2732173b5713270a387b175b193b573914343717031) = box27689_5_gram21_run0 :=
  box27689_5_gram21_run0_eq

def box27689_5_gram21 : Tree 12 := .close 17 0x7152753252b675a352a3b273a2732173b5713270a387b175b193b573914343717031
private theorem box27689_5_gram21_checked : box27689_5_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram21_run (by decide +kernel)

def box27689_5_gram19 : Tree 12 := .split 0 0x0 3 7 (57726157990841) box27689_5_gram20 box27689_5_gram21
private theorem box27689_5_gram19_checked : box27689_5_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram19_run box27689_5_gram19_left_eq box27689_5_gram19_right_eq box27689_5_gram20_checked box27689_5_gram21_checked

def box27689_5_gram15 : Tree 12 := .split 2 0xa38797b4 1 7 (-77427599344694) box27689_5_gram16 box27689_5_gram19
private theorem box27689_5_gram15_checked : box27689_5_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram15_run box27689_5_gram15_left_eq box27689_5_gram15_right_eq box27689_5_gram16_checked box27689_5_gram19_checked

def box27689_5_gram13 : Tree 12 := .split 0 0x0 3 7 (46320131791667) box27689_5_gram14 box27689_5_gram15
private theorem box27689_5_gram13_checked : box27689_5_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram13_run box27689_5_gram13_left_eq box27689_5_gram13_right_eq box27689_5_gram14_checked box27689_5_gram15_checked

def box27689_5_gram7 : Tree 12 := .split 4 0x43755471b38775a3 1 7 (-89116408366095) box27689_5_gram8 box27689_5_gram13
private theorem box27689_5_gram7_checked : box27689_5_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram7_run box27689_5_gram7_left_eq box27689_5_gram7_right_eq box27689_5_gram8_checked box27689_5_gram13_checked

private def box27689_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram6_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_5_gram22_run0 : Option (Grid 12) := box27689_5_gram22_run0Rows.map Grid.ofRows
private theorem box27689_5_gram22_run0_eq : (box27689_5_gram6_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_5_gram22_run0 := by decide +kernel

private theorem box27689_5_gram22_run : box27689_5_gram6_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_5_gram22_run0 :=
  box27689_5_gram22_run0_eq

private def box27689_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram22_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27689_5_gram22_left : Option (Grid 12) := box27689_5_gram22_leftRows.map Grid.ofRows
private theorem box27689_5_gram22_left_eq : splitChild? row27689Orientation.signs box27689_5_gram22_run0 0 0 1 7 (-89116408366095) false = box27689_5_gram22_left := by decide +kernel

private def box27689_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram22_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27689_5_gram22_right : Option (Grid 12) := box27689_5_gram22_rightRows.map Grid.ofRows
private theorem box27689_5_gram22_right_eq : splitChild? row27689Orientation.signs box27689_5_gram22_run0 0 0 1 7 (-89116408366095) true = box27689_5_gram22_right := by decide +kernel

private def box27689_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531))).map Grid.toRows)
private def box27689_5_gram23_run0 : Option (Grid 12) := box27689_5_gram23_run0Rows.map Grid.ofRows
private theorem box27689_5_gram23_run0_eq : (box27689_5_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531)) = box27689_5_gram23_run0 := by decide +kernel

private theorem box27689_5_gram23_run : box27689_5_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531) = box27689_5_gram23_run0 :=
  box27689_5_gram23_run0_eq

def box27689_5_gram23 : Tree 12 := .close 5 0xa37575a375a885a77531
private theorem box27689_5_gram23_checked : box27689_5_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram23_run (by decide +kernel)

private def box27689_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187))).map Grid.toRows)
private def box27689_5_gram24_run0 : Option (Grid 12) := box27689_5_gram24_run0Rows.map Grid.ofRows
private theorem box27689_5_gram24_run0_eq : (box27689_5_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187)) = box27689_5_gram24_run0 := by decide +kernel

private theorem box27689_5_gram24_run : box27689_5_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187) = box27689_5_gram24_run0 :=
  box27689_5_gram24_run0_eq

private def box27689_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram24_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27689_5_gram24_left : Option (Grid 12) := box27689_5_gram24_leftRows.map Grid.ofRows
private theorem box27689_5_gram24_left_eq : splitChild? row27689Orientation.signs box27689_5_gram24_run0 0 0 3 7 (91944236588365) false = box27689_5_gram24_left := by decide +kernel

private def box27689_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram24_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27689_5_gram24_right : Option (Grid 12) := box27689_5_gram24_rightRows.map Grid.ofRows
private theorem box27689_5_gram24_right_eq : splitChild? row27689Orientation.signs box27689_5_gram24_run0 0 0 3 7 (91944236588365) true = box27689_5_gram24_right := by decide +kernel

private def box27689_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram24_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_5_gram25_run0 : Option (Grid 12) := box27689_5_gram25_run0Rows.map Grid.ofRows
private theorem box27689_5_gram25_run0_eq : (box27689_5_gram24_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_5_gram25_run0 := by decide +kernel

private theorem box27689_5_gram25_run : box27689_5_gram24_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_5_gram25_run0 :=
  box27689_5_gram25_run0_eq

private def box27689_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram25_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27689_5_gram25_left : Option (Grid 12) := box27689_5_gram25_leftRows.map Grid.ofRows
private theorem box27689_5_gram25_left_eq : splitChild? row27689Orientation.signs box27689_5_gram25_run0 0 0 1 7 (-77427599344694) false = box27689_5_gram25_left := by decide +kernel

private def box27689_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram25_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27689_5_gram25_right : Option (Grid 12) := box27689_5_gram25_rightRows.map Grid.ofRows
private theorem box27689_5_gram25_right_eq : splitChild? row27689Orientation.signs box27689_5_gram25_run0 0 0 1 7 (-77427599344694) true = box27689_5_gram25_right := by decide +kernel

private def box27689_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram25_left.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_5_gram26_run0 : Option (Grid 12) := box27689_5_gram26_run0Rows.map Grid.ofRows
private theorem box27689_5_gram26_run0_eq : (box27689_5_gram25_left.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_5_gram26_run0 := by decide +kernel

private theorem box27689_5_gram26_run : box27689_5_gram25_left.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_5_gram26_run0 :=
  box27689_5_gram26_run0_eq

def box27689_5_gram26 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_5_gram26_checked : box27689_5_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram26_run (by decide +kernel)

private def box27689_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram25_right.bind (run row27689Orientation.signs 12 0x61a5b37575a3b573537170515031a18775a3817353717031))).map Grid.toRows)
private def box27689_5_gram27_run0 : Option (Grid 12) := box27689_5_gram27_run0Rows.map Grid.ofRows
private theorem box27689_5_gram27_run0_eq : (box27689_5_gram25_right.bind (run row27689Orientation.signs 12 0x61a5b37575a3b573537170515031a18775a3817353717031)) = box27689_5_gram27_run0 := by decide +kernel

private theorem box27689_5_gram27_run : box27689_5_gram25_right.bind (run row27689Orientation.signs 12 0x61a5b37575a3b573537170515031a18775a3817353717031) = box27689_5_gram27_run0 :=
  box27689_5_gram27_run0_eq

private def box27689_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram27_run0 0 0 3 7 (80538210389190) false).map Grid.toRows)
private def box27689_5_gram27_left : Option (Grid 12) := box27689_5_gram27_leftRows.map Grid.ofRows
private theorem box27689_5_gram27_left_eq : splitChild? row27689Orientation.signs box27689_5_gram27_run0 0 0 3 7 (80538210389190) false = box27689_5_gram27_left := by decide +kernel

private def box27689_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram27_run0 0 0 3 7 (80538210389190) true).map Grid.toRows)
private def box27689_5_gram27_right : Option (Grid 12) := box27689_5_gram27_rightRows.map Grid.ofRows
private theorem box27689_5_gram27_right_eq : splitChild? row27689Orientation.signs box27689_5_gram27_run0 0 0 3 7 (80538210389190) true = box27689_5_gram27_right := by decide +kernel

private def box27689_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram27_left.bind (run row27689Orientation.signs 12 0xb765b5627652762152b6617575a3b573b273527321733270))).map Grid.toRows)
private def box27689_5_gram28_run0 : Option (Grid 12) := box27689_5_gram28_run0Rows.map Grid.ofRows
private theorem box27689_5_gram28_run0_eq : (box27689_5_gram27_left.bind (run row27689Orientation.signs 12 0xb765b5627652762152b6617575a3b573b273527321733270)) = box27689_5_gram28_run0 := by decide +kernel

private theorem box27689_5_gram28_run : box27689_5_gram27_left.bind (run row27689Orientation.signs 12 0xb765b5627652762152b6617575a3b573b273527321733270) = box27689_5_gram28_run0 :=
  box27689_5_gram28_run0_eq

def box27689_5_gram28 : Tree 12 := .close 12 0xb765b5627652762152b6617575a3b573b273527321733270
private theorem box27689_5_gram28_checked : box27689_5_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram28_run (by decide +kernel)

private def box27689_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram27_right.bind (run row27689Orientation.signs 3 0x73a553717531))).map Grid.toRows)
private def box27689_5_gram29_run0 : Option (Grid 12) := box27689_5_gram29_run0Rows.map Grid.ofRows
private theorem box27689_5_gram29_run0_eq : (box27689_5_gram27_right.bind (run row27689Orientation.signs 3 0x73a553717531)) = box27689_5_gram29_run0 := by decide +kernel

private theorem box27689_5_gram29_run : box27689_5_gram27_right.bind (run row27689Orientation.signs 3 0x73a553717531) = box27689_5_gram29_run0 :=
  box27689_5_gram29_run0_eq

def box27689_5_gram29 : Tree 12 := .close 3 0x73a553717531
private theorem box27689_5_gram29_checked : box27689_5_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram29_run (by decide +kernel)

def box27689_5_gram27 : Tree 12 := .split 12 0x61a5b37575a3b573537170515031a18775a3817353717031 3 7 (80538210389190) box27689_5_gram28 box27689_5_gram29
private theorem box27689_5_gram27_checked : box27689_5_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram27_run box27689_5_gram27_left_eq box27689_5_gram27_right_eq box27689_5_gram28_checked box27689_5_gram29_checked

def box27689_5_gram25 : Tree 12 := .split 1 0xa387 1 7 (-77427599344694) box27689_5_gram26 box27689_5_gram27
private theorem box27689_5_gram25_checked : box27689_5_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram25_run box27689_5_gram25_left_eq box27689_5_gram25_right_eq box27689_5_gram26_checked box27689_5_gram27_checked

private def box27689_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_5_gram30_run0 : Option (Grid 12) := box27689_5_gram30_run0Rows.map Grid.ofRows
private theorem box27689_5_gram30_run0_eq : (box27689_5_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_5_gram30_run0 := by decide +kernel

private theorem box27689_5_gram30_run : box27689_5_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_5_gram30_run0 :=
  box27689_5_gram30_run0_eq

def box27689_5_gram30 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_5_gram30_checked : box27689_5_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram30_run (by decide +kernel)

def box27689_5_gram24 : Tree 12 := .split 5 0x5073705175a375a1a187 3 7 (91944236588365) box27689_5_gram25 box27689_5_gram30
private theorem box27689_5_gram24_checked : box27689_5_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram24_run box27689_5_gram24_left_eq box27689_5_gram24_right_eq box27689_5_gram25_checked box27689_5_gram30_checked

def box27689_5_gram22 : Tree 12 := .split 1 0xa387 1 7 (-89116408366095) box27689_5_gram23 box27689_5_gram24
private theorem box27689_5_gram22_checked : box27689_5_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram22_run box27689_5_gram22_left_eq box27689_5_gram22_right_eq box27689_5_gram23_checked box27689_5_gram24_checked

def box27689_5_gram6 : Tree 12 := .split 0 0x0 3 7 (69132184190016) box27689_5_gram7 box27689_5_gram22
theorem box27689_5_gram6_checked : box27689_5_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram6_run box27689_5_gram6_left_eq box27689_5_gram6_right_eq box27689_5_gram7_checked box27689_5_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
