module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

/-! # Gram checks for row 30654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_0_gram17_run : box30654_0_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_0_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_0_gram1_right

private def box30654_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram1_right 0 0 6 7 (61246738316794) false).map Grid.toRows)
private def box30654_0_gram17_left : Option (Grid 12) := box30654_0_gram17_leftRows.map Grid.ofRows
private theorem box30654_0_gram17_left_eq : splitChild? row30654Orientation.signs box30654_0_gram1_right 0 0 6 7 (61246738316794) false = box30654_0_gram17_left := by decide +kernel

private def box30654_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram1_right 0 0 6 7 (61246738316794) true).map Grid.toRows)
private def box30654_0_gram17_right : Option (Grid 12) := box30654_0_gram17_rightRows.map Grid.ofRows
private theorem box30654_0_gram17_right_eq : splitChild? row30654Orientation.signs box30654_0_gram1_right 0 0 6 7 (61246738316794) true = box30654_0_gram17_right := by decide +kernel

private def box30654_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram17_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_0_gram18_run0 : Option (Grid 12) := box30654_0_gram18_run0Rows.map Grid.ofRows
private theorem box30654_0_gram18_run0_eq : (box30654_0_gram17_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2ba72b2766472)) = box30654_0_gram18_run0 := by decide +kernel

private theorem box30654_0_gram18_run : box30654_0_gram17_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2ba72b2766472) = box30654_0_gram18_run0 :=
  box30654_0_gram18_run0_eq

private def box30654_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram18_run0 0 0 6 8 (-61246738316794) false).map Grid.toRows)
private def box30654_0_gram18_left : Option (Grid 12) := box30654_0_gram18_leftRows.map Grid.ofRows
private theorem box30654_0_gram18_left_eq : splitChild? row30654Orientation.signs box30654_0_gram18_run0 0 0 6 8 (-61246738316794) false = box30654_0_gram18_left := by decide +kernel

private def box30654_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram18_run0 0 0 6 8 (-61246738316794) true).map Grid.toRows)
private def box30654_0_gram18_right : Option (Grid 12) := box30654_0_gram18_rightRows.map Grid.ofRows
private theorem box30654_0_gram18_right_eq : splitChild? row30654Orientation.signs box30654_0_gram18_run0 0 0 6 8 (-61246738316794) true = box30654_0_gram18_right := by decide +kernel

private def box30654_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram18_left.bind (run row30654Orientation.signs 32 0xa4b9b3a9a3b6a2b682b6b5a6ba7676b2b462b3a963b864a7a3b6ba76b27676b2b3a963b8a3b6ba76b876b27676b263b8b876b27676b263a875a6a586b27676b2))).map Grid.toRows)
private def box30654_0_gram19_run0 : Option (Grid 12) := box30654_0_gram19_run0Rows.map Grid.ofRows
private theorem box30654_0_gram19_run0_eq : (box30654_0_gram18_left.bind (run row30654Orientation.signs 32 0xa4b9b3a9a3b6a2b682b6b5a6ba7676b2b462b3a963b864a7a3b6ba76b27676b2b3a963b8a3b6ba76b876b27676b263b8b876b27676b263a875a6a586b27676b2)) = box30654_0_gram19_run0 := by decide +kernel

private theorem box30654_0_gram19_run : box30654_0_gram18_left.bind (run row30654Orientation.signs 32 0xa4b9b3a9a3b6a2b682b6b5a6ba7676b2b462b3a963b864a7a3b6ba76b27676b2b3a963b8a3b6ba76b876b27676b263b8b876b27676b263a875a6a586b27676b2) = box30654_0_gram19_run0 :=
  box30654_0_gram19_run0_eq

private def box30654_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram19_run0 0 0 6 8 (-85065168438236) false).map Grid.toRows)
private def box30654_0_gram19_left : Option (Grid 12) := box30654_0_gram19_leftRows.map Grid.ofRows
private theorem box30654_0_gram19_left_eq : splitChild? row30654Orientation.signs box30654_0_gram19_run0 0 0 6 8 (-85065168438236) false = box30654_0_gram19_left := by decide +kernel

private def box30654_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram19_run0 0 0 6 8 (-85065168438236) true).map Grid.toRows)
private def box30654_0_gram19_right : Option (Grid 12) := box30654_0_gram19_rightRows.map Grid.ofRows
private theorem box30654_0_gram19_right_eq : splitChild? row30654Orientation.signs box30654_0_gram19_run0 0 0 6 8 (-85065168438236) true = box30654_0_gram19_right := by decide +kernel

private def box30654_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram19_left.bind (run row30654Orientation.signs 23 0x80424051504180b350b354a2b082b07270327386527632b5805363b853b832b863a853a8a5867586b87684768276))).map Grid.toRows)
private def box30654_0_gram20_run0 : Option (Grid 12) := box30654_0_gram20_run0Rows.map Grid.ofRows
private theorem box30654_0_gram20_run0_eq : (box30654_0_gram19_left.bind (run row30654Orientation.signs 23 0x80424051504180b350b354a2b082b07270327386527632b5805363b853b832b863a853a8a5867586b87684768276)) = box30654_0_gram20_run0 := by decide +kernel

private theorem box30654_0_gram20_run : box30654_0_gram19_left.bind (run row30654Orientation.signs 23 0x80424051504180b350b354a2b082b07270327386527632b5805363b853b832b863a853a8a5867586b87684768276) = box30654_0_gram20_run0 :=
  box30654_0_gram20_run0_eq

def box30654_0_gram20 : Tree 12 := .close 23 0x80424051504180b350b354a2b082b07270327386527632b5805363b853b832b863a853a8a5867586b87684768276
private theorem box30654_0_gram20_checked : box30654_0_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram20_run (by decide +kernel)

private def box30654_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram19_right.bind (run row30654Orientation.signs 25 0xb083b07280727062604270324051738632b550b354a2b082b062b052605263b853b864a742a75287a786a5867586b8768276))).map Grid.toRows)
private def box30654_0_gram21_run0 : Option (Grid 12) := box30654_0_gram21_run0Rows.map Grid.ofRows
private theorem box30654_0_gram21_run0_eq : (box30654_0_gram19_right.bind (run row30654Orientation.signs 25 0xb083b07280727062604270324051738632b550b354a2b082b062b052605263b853b864a742a75287a786a5867586b8768276)) = box30654_0_gram21_run0 := by decide +kernel

private theorem box30654_0_gram21_run : box30654_0_gram19_right.bind (run row30654Orientation.signs 25 0xb083b07280727062604270324051738632b550b354a2b082b062b052605263b853b864a742a75287a786a5867586b8768276) = box30654_0_gram21_run0 :=
  box30654_0_gram21_run0_eq

def box30654_0_gram21 : Tree 12 := .close 25 0xb083b07280727062604270324051738632b550b354a2b082b062b052605263b853b864a742a75287a786a5867586b8768276
private theorem box30654_0_gram21_checked : box30654_0_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram21_run (by decide +kernel)

def box30654_0_gram19 : Tree 12 := .split 32 0xa4b9b3a9a3b6a2b682b6b5a6ba7676b2b462b3a963b864a7a3b6ba76b27676b2b3a963b8a3b6ba76b876b27676b263b8b876b27676b263a875a6a586b27676b2 6 8 (-85065168438236) box30654_0_gram20 box30654_0_gram21
private theorem box30654_0_gram19_checked : box30654_0_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram19_run box30654_0_gram19_left_eq box30654_0_gram19_right_eq box30654_0_gram20_checked box30654_0_gram21_checked

private def box30654_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram18_right.bind (run row30654Orientation.signs 32 0x5421213031205287758632b586a531757154215454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a5867586b4867386ba76b87684768276a3b563b586a576b264a782b6b5a675a6a586ba76b276638576b2))).map Grid.toRows)
private def box30654_0_gram22_run0 : Option (Grid 12) := box30654_0_gram22_run0Rows.map Grid.ofRows
private theorem box30654_0_gram22_run0_eq : (box30654_0_gram18_right.bind (run row30654Orientation.signs 32 0x5421213031205287758632b586a531757154215454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a5867586b4867386ba76b87684768276a3b563b586a576b264a782b6b5a675a6a586ba76b276638576b2)) = box30654_0_gram22_run0 := by decide +kernel

private def box30654_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram22_run0.bind (run row30654Orientation.signs 9 0x5421213031205287758632b586a531757154))).map Grid.toRows)
private def box30654_0_gram22_run32 : Option (Grid 12) := box30654_0_gram22_run32Rows.map Grid.ofRows
private theorem box30654_0_gram22_run32_eq : (box30654_0_gram22_run0.bind (run row30654Orientation.signs 9 0x5421213031205287758632b586a531757154)) = box30654_0_gram22_run32 := by decide +kernel

private theorem box30654_0_gram22_run : box30654_0_gram18_right.bind (run row30654Orientation.signs 41 0x5421213031205287758632b586a531757154215454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a5867586b4867386ba76b87684768276a3b563b586a576b264a782b6b5a675a6a586ba76b276638576b2) = box30654_0_gram22_run32 :=
  run_from_eq row30654Orientation.signs 32 9 0x5421213031205287758632b586a531757154215454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a5867586b4867386ba76b87684768276a3b563b586a576b264a782b6b5a675a6a586ba76b276638576b2 box30654_0_gram22_run0_eq (box30654_0_gram22_run32_eq)

def box30654_0_gram22 : Tree 12 := .close 41 0x5421213031205287758632b586a531757154215454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a5867586b4867386ba76b87684768276a3b563b586a576b264a782b6b5a675a6a586ba76b276638576b2
private theorem box30654_0_gram22_checked : box30654_0_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram22_run (by decide +kernel)

def box30654_0_gram18 : Tree 12 := .split 7 0xb27676b2b27676b2ba72b2766472 6 8 (-61246738316794) box30654_0_gram19 box30654_0_gram22
private theorem box30654_0_gram18_checked : box30654_0_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram18_run box30654_0_gram18_left_eq box30654_0_gram18_right_eq box30654_0_gram19_checked box30654_0_gram22_checked

private def box30654_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram17_right.bind (run row30654Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30654_0_gram23_run0 : Option (Grid 12) := box30654_0_gram23_run0Rows.map Grid.ofRows
private theorem box30654_0_gram23_run0_eq : (box30654_0_gram17_right.bind (run row30654Orientation.signs 1 0xb276)) = box30654_0_gram23_run0 := by decide +kernel

private theorem box30654_0_gram23_run : box30654_0_gram17_right.bind (run row30654Orientation.signs 1 0xb276) = box30654_0_gram23_run0 :=
  box30654_0_gram23_run0_eq

private def box30654_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram23_run0 0 0 6 8 (-61246738316794) false).map Grid.toRows)
private def box30654_0_gram23_left : Option (Grid 12) := box30654_0_gram23_leftRows.map Grid.ofRows
private theorem box30654_0_gram23_left_eq : splitChild? row30654Orientation.signs box30654_0_gram23_run0 0 0 6 8 (-61246738316794) false = box30654_0_gram23_left := by decide +kernel

private def box30654_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram23_run0 0 0 6 8 (-61246738316794) true).map Grid.toRows)
private def box30654_0_gram23_right : Option (Grid 12) := box30654_0_gram23_rightRows.map Grid.ofRows
private theorem box30654_0_gram23_right_eq : splitChild? row30654Orientation.signs box30654_0_gram23_run0 0 0 6 8 (-61246738316794) true = box30654_0_gram23_right := by decide +kernel

private theorem box30654_0_gram24_run : box30654_0_gram23_left.bind (run row30654Orientation.signs 0 0x0) = box30654_0_gram23_left :=
  run_from_zero row30654Orientation.signs 0 box30654_0_gram23_left

private def box30654_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram23_left 0 0 6 7 (85065168438236) false).map Grid.toRows)
private def box30654_0_gram24_left : Option (Grid 12) := box30654_0_gram24_leftRows.map Grid.ofRows
private theorem box30654_0_gram24_left_eq : splitChild? row30654Orientation.signs box30654_0_gram23_left 0 0 6 7 (85065168438236) false = box30654_0_gram24_left := by decide +kernel

private def box30654_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram23_left 0 0 6 7 (85065168438236) true).map Grid.toRows)
private def box30654_0_gram24_right : Option (Grid 12) := box30654_0_gram24_rightRows.map Grid.ofRows
private theorem box30654_0_gram24_right_eq : splitChild? row30654Orientation.signs box30654_0_gram23_left 0 0 6 7 (85065168438236) true = box30654_0_gram24_right := by decide +kernel

private def box30654_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram24_left.bind (run row30654Orientation.signs 2 0xba72b276))).map Grid.toRows)
private def box30654_0_gram25_run0 : Option (Grid 12) := box30654_0_gram25_run0Rows.map Grid.ofRows
private theorem box30654_0_gram25_run0_eq : (box30654_0_gram24_left.bind (run row30654Orientation.signs 2 0xba72b276)) = box30654_0_gram25_run0 := by decide +kernel

private theorem box30654_0_gram25_run : box30654_0_gram24_left.bind (run row30654Orientation.signs 2 0xba72b276) = box30654_0_gram25_run0 :=
  box30654_0_gram25_run0_eq

private def box30654_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram25_run0 0 0 6 8 (-85065168438236) false).map Grid.toRows)
private def box30654_0_gram25_left : Option (Grid 12) := box30654_0_gram25_leftRows.map Grid.ofRows
private theorem box30654_0_gram25_left_eq : splitChild? row30654Orientation.signs box30654_0_gram25_run0 0 0 6 8 (-85065168438236) false = box30654_0_gram25_left := by decide +kernel

private def box30654_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram25_run0 0 0 6 8 (-85065168438236) true).map Grid.toRows)
private def box30654_0_gram25_right : Option (Grid 12) := box30654_0_gram25_rightRows.map Grid.ofRows
private theorem box30654_0_gram25_right_eq : splitChild? row30654Orientation.signs box30654_0_gram25_run0 0 0 6 8 (-85065168438236) true = box30654_0_gram25_right := by decide +kernel

private def box30654_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram25_left.bind (run row30654Orientation.signs 6 0xa36563a8a3b663b863a8a586))).map Grid.toRows)
private def box30654_0_gram26_run0 : Option (Grid 12) := box30654_0_gram26_run0Rows.map Grid.ofRows
private theorem box30654_0_gram26_run0_eq : (box30654_0_gram25_left.bind (run row30654Orientation.signs 6 0xa36563a8a3b663b863a8a586)) = box30654_0_gram26_run0 := by decide +kernel

private theorem box30654_0_gram26_run : box30654_0_gram25_left.bind (run row30654Orientation.signs 6 0xa36563a8a3b663b863a8a586) = box30654_0_gram26_run0 :=
  box30654_0_gram26_run0_eq

private def box30654_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram26_run0 0 0 6 7 (73155953377515) false).map Grid.toRows)
private def box30654_0_gram26_left : Option (Grid 12) := box30654_0_gram26_leftRows.map Grid.ofRows
private theorem box30654_0_gram26_left_eq : splitChild? row30654Orientation.signs box30654_0_gram26_run0 0 0 6 7 (73155953377515) false = box30654_0_gram26_left := by decide +kernel

private def box30654_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram26_run0 0 0 6 7 (73155953377515) true).map Grid.toRows)
private def box30654_0_gram26_right : Option (Grid 12) := box30654_0_gram26_rightRows.map Grid.ofRows
private theorem box30654_0_gram26_right_eq : splitChild? row30654Orientation.signs box30654_0_gram26_run0 0 0 6 7 (73155953377515) true = box30654_0_gram26_right := by decide +kernel

private def box30654_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram26_left.bind (run row30654Orientation.signs 14 0xa4b9b4a6a4b964b7ba76b462b3a964b764a782b675a6a786ba76b276))).map Grid.toRows)
private def box30654_0_gram27_run0 : Option (Grid 12) := box30654_0_gram27_run0Rows.map Grid.ofRows
private theorem box30654_0_gram27_run0_eq : (box30654_0_gram26_left.bind (run row30654Orientation.signs 14 0xa4b9b4a6a4b964b7ba76b462b3a964b764a782b675a6a786ba76b276)) = box30654_0_gram27_run0 := by decide +kernel

private theorem box30654_0_gram27_run : box30654_0_gram26_left.bind (run row30654Orientation.signs 14 0xa4b9b4a6a4b964b7ba76b462b3a964b764a782b675a6a786ba76b276) = box30654_0_gram27_run0 :=
  box30654_0_gram27_run0_eq

private def box30654_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram27_run0 0 0 6 8 (-96974383498957) false).map Grid.toRows)
private def box30654_0_gram27_left : Option (Grid 12) := box30654_0_gram27_leftRows.map Grid.ofRows
private theorem box30654_0_gram27_left_eq : splitChild? row30654Orientation.signs box30654_0_gram27_run0 0 0 6 8 (-96974383498957) false = box30654_0_gram27_left := by decide +kernel

private def box30654_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram27_run0 0 0 6 8 (-96974383498957) true).map Grid.toRows)
private def box30654_0_gram27_right : Option (Grid 12) := box30654_0_gram27_rightRows.map Grid.ofRows
private theorem box30654_0_gram27_right_eq : splitChild? row30654Orientation.signs box30654_0_gram27_run0 0 0 6 8 (-96974383498957) true = box30654_0_gram27_right := by decide +kernel

private def box30654_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram27_left.bind (run row30654Orientation.signs 32 0x716464a271a261a26472a762a152a1424251a2415241a421213032b6527631b5b1a56185a1758175a165b174715463b863a853a854a7a2b6b5a675a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_0_gram28_run0 : Option (Grid 12) := box30654_0_gram28_run0Rows.map Grid.ofRows
private theorem box30654_0_gram28_run0_eq : (box30654_0_gram27_left.bind (run row30654Orientation.signs 32 0x716464a271a261a26472a762a152a1424251a2415241a421213032b6527631b5b1a56185a1758175a165b174715463b863a853a854a7a2b6b5a675a6ba86a786a5867586b876)) = box30654_0_gram28_run0 := by decide +kernel

private def box30654_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram28_run0.bind (run row30654Orientation.signs 3 0x716464a271a2))).map Grid.toRows)
private def box30654_0_gram28_run32 : Option (Grid 12) := box30654_0_gram28_run32Rows.map Grid.ofRows
private theorem box30654_0_gram28_run32_eq : (box30654_0_gram28_run0.bind (run row30654Orientation.signs 3 0x716464a271a2)) = box30654_0_gram28_run32 := by decide +kernel

private theorem box30654_0_gram28_run : box30654_0_gram27_left.bind (run row30654Orientation.signs 35 0x716464a271a261a26472a762a152a1424251a2415241a421213032b6527631b5b1a56185a1758175a165b174715463b863a853a854a7a2b6b5a675a6ba86a786a5867586b876) = box30654_0_gram28_run32 :=
  run_from_eq row30654Orientation.signs 32 3 0x716464a271a261a26472a762a152a1424251a2415241a421213032b6527631b5b1a56185a1758175a165b174715463b863a853a854a7a2b6b5a675a6ba86a786a5867586b876 box30654_0_gram28_run0_eq (box30654_0_gram28_run32_eq)

def box30654_0_gram28 : Tree 12 := .close 35 0x716464a271a261a26472a762a152a1424251a2415241a421213032b6527631b5b1a56185a1758175a165b174715463b863a853a854a7a2b6b5a675a6ba86a786a5867586b876
private theorem box30654_0_gram28_checked : box30654_0_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram28_run (by decide +kernel)

private def box30654_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram27_right.bind (run row30654Orientation.signs 20 0x3210317571a421a4a152213032b53175a165715453a854a75287b5a675a6a786a586758673868276))).map Grid.toRows)
private def box30654_0_gram29_run0 : Option (Grid 12) := box30654_0_gram29_run0Rows.map Grid.ofRows
private theorem box30654_0_gram29_run0_eq : (box30654_0_gram27_right.bind (run row30654Orientation.signs 20 0x3210317571a421a4a152213032b53175a165715453a854a75287b5a675a6a786a586758673868276)) = box30654_0_gram29_run0 := by decide +kernel

private theorem box30654_0_gram29_run : box30654_0_gram27_right.bind (run row30654Orientation.signs 20 0x3210317571a421a4a152213032b53175a165715453a854a75287b5a675a6a786a586758673868276) = box30654_0_gram29_run0 :=
  box30654_0_gram29_run0_eq

def box30654_0_gram29 : Tree 12 := .close 20 0x3210317571a421a4a152213032b53175a165715453a854a75287b5a675a6a786a586758673868276
private theorem box30654_0_gram29_checked : box30654_0_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram29_run (by decide +kernel)

def box30654_0_gram27 : Tree 12 := .split 14 0xa4b9b4a6a4b964b7ba76b462b3a964b764a782b675a6a786ba76b276 6 8 (-96974383498957) box30654_0_gram28 box30654_0_gram29
private theorem box30654_0_gram27_checked : box30654_0_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram27_run box30654_0_gram27_left_eq box30654_0_gram27_right_eq box30654_0_gram28_checked box30654_0_gram29_checked

private def box30654_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram26_right.bind (run row30654Orientation.signs 8 0xa4b964b742b7b46264b764a7ba76b276))).map Grid.toRows)
private def box30654_0_gram30_run0 : Option (Grid 12) := box30654_0_gram30_run0Rows.map Grid.ofRows
private theorem box30654_0_gram30_run0_eq : (box30654_0_gram26_right.bind (run row30654Orientation.signs 8 0xa4b964b742b7b46264b764a7ba76b276)) = box30654_0_gram30_run0 := by decide +kernel

private theorem box30654_0_gram30_run : box30654_0_gram26_right.bind (run row30654Orientation.signs 8 0xa4b964b742b7b46264b764a7ba76b276) = box30654_0_gram30_run0 :=
  box30654_0_gram30_run0_eq

private def box30654_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram30_run0 0 0 6 8 (-96974383498957) false).map Grid.toRows)
private def box30654_0_gram30_left : Option (Grid 12) := box30654_0_gram30_leftRows.map Grid.ofRows
private theorem box30654_0_gram30_left_eq : splitChild? row30654Orientation.signs box30654_0_gram30_run0 0 0 6 8 (-96974383498957) false = box30654_0_gram30_left := by decide +kernel

private def box30654_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram30_run0 0 0 6 8 (-96974383498957) true).map Grid.toRows)
private def box30654_0_gram30_right : Option (Grid 12) := box30654_0_gram30_rightRows.map Grid.ofRows
private theorem box30654_0_gram30_right_eq : splitChild? row30654Orientation.signs box30654_0_gram30_run0 0 0 6 8 (-96974383498957) true = box30654_0_gram30_right := by decide +kernel

private def box30654_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram30_left.bind (run row30654Orientation.signs 22 0xa4212130312032b631b5b1a5a175a165b1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586b876))).map Grid.toRows)
private def box30654_0_gram31_run0 : Option (Grid 12) := box30654_0_gram31_run0Rows.map Grid.ofRows
private theorem box30654_0_gram31_run0_eq : (box30654_0_gram30_left.bind (run row30654Orientation.signs 22 0xa4212130312032b631b5b1a5a175a165b1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586b876)) = box30654_0_gram31_run0 := by decide +kernel

private theorem box30654_0_gram31_run : box30654_0_gram30_left.bind (run row30654Orientation.signs 22 0xa4212130312032b631b5b1a5a175a165b1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586b876) = box30654_0_gram31_run0 :=
  box30654_0_gram31_run0_eq

def box30654_0_gram31 : Tree 12 := .close 22 0xa4212130312032b631b5b1a5a175a165b1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586b876
private theorem box30654_0_gram31_checked : box30654_0_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram31_run (by decide +kernel)

private def box30654_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram30_right.bind (run row30654Orientation.signs 15 0x3210317571a421a432b67386a175a165715463a853a854a775a6a786a586))).map Grid.toRows)
private def box30654_0_gram32_run0 : Option (Grid 12) := box30654_0_gram32_run0Rows.map Grid.ofRows
private theorem box30654_0_gram32_run0_eq : (box30654_0_gram30_right.bind (run row30654Orientation.signs 15 0x3210317571a421a432b67386a175a165715463a853a854a775a6a786a586)) = box30654_0_gram32_run0 := by decide +kernel

private theorem box30654_0_gram32_run : box30654_0_gram30_right.bind (run row30654Orientation.signs 15 0x3210317571a421a432b67386a175a165715463a853a854a775a6a786a586) = box30654_0_gram32_run0 :=
  box30654_0_gram32_run0_eq

def box30654_0_gram32 : Tree 12 := .close 15 0x3210317571a421a432b67386a175a165715463a853a854a775a6a786a586
private theorem box30654_0_gram32_checked : box30654_0_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram32_run (by decide +kernel)

def box30654_0_gram30 : Tree 12 := .split 8 0xa4b964b742b7b46264b764a7ba76b276 6 8 (-96974383498957) box30654_0_gram31 box30654_0_gram32
private theorem box30654_0_gram30_checked : box30654_0_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram30_run box30654_0_gram30_left_eq box30654_0_gram30_right_eq box30654_0_gram31_checked box30654_0_gram32_checked

def box30654_0_gram26 : Tree 12 := .split 6 0xa36563a8a3b663b863a8a586 6 7 (73155953377515) box30654_0_gram27 box30654_0_gram30
private theorem box30654_0_gram26_checked : box30654_0_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram26_run box30654_0_gram26_left_eq box30654_0_gram26_right_eq box30654_0_gram27_checked box30654_0_gram30_checked

private def box30654_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram25_right.bind (run row30654Orientation.signs 6 0x63b863a864a782b675a6a586))).map Grid.toRows)
private def box30654_0_gram33_run0 : Option (Grid 12) := box30654_0_gram33_run0Rows.map Grid.ofRows
private theorem box30654_0_gram33_run0_eq : (box30654_0_gram25_right.bind (run row30654Orientation.signs 6 0x63b863a864a782b675a6a586)) = box30654_0_gram33_run0 := by decide +kernel

private theorem box30654_0_gram33_run : box30654_0_gram25_right.bind (run row30654Orientation.signs 6 0x63b863a864a782b675a6a586) = box30654_0_gram33_run0 :=
  box30654_0_gram33_run0_eq

private def box30654_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram33_run0 0 0 6 7 (73155953377515) false).map Grid.toRows)
private def box30654_0_gram33_left : Option (Grid 12) := box30654_0_gram33_leftRows.map Grid.ofRows
private theorem box30654_0_gram33_left_eq : splitChild? row30654Orientation.signs box30654_0_gram33_run0 0 0 6 7 (73155953377515) false = box30654_0_gram33_left := by decide +kernel

private def box30654_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram33_run0 0 0 6 7 (73155953377515) true).map Grid.toRows)
private def box30654_0_gram33_right : Option (Grid 12) := box30654_0_gram33_rightRows.map Grid.ofRows
private theorem box30654_0_gram33_right_eq : splitChild? row30654Orientation.signs box30654_0_gram33_run0 0 0 6 7 (73155953377515) true = box30654_0_gram33_right := by decide +kernel

private def box30654_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram33_left.bind (run row30654Orientation.signs 16 0xa4b9b3a9a3b6b4a6ba76a4b9b3a963b864a7a3b6b4a6a786ba76b876b2766472))).map Grid.toRows)
private def box30654_0_gram34_run0 : Option (Grid 12) := box30654_0_gram34_run0Rows.map Grid.ofRows
private theorem box30654_0_gram34_run0_eq : (box30654_0_gram33_left.bind (run row30654Orientation.signs 16 0xa4b9b3a9a3b6b4a6ba76a4b9b3a963b864a7a3b6b4a6a786ba76b876b2766472)) = box30654_0_gram34_run0 := by decide +kernel

private theorem box30654_0_gram34_run : box30654_0_gram33_left.bind (run row30654Orientation.signs 16 0xa4b9b3a9a3b6b4a6ba76a4b9b3a963b864a7a3b6b4a6a786ba76b876b2766472) = box30654_0_gram34_run0 :=
  box30654_0_gram34_run0_eq

private def box30654_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram34_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box30654_0_gram34_left : Option (Grid 12) := box30654_0_gram34_leftRows.map Grid.ofRows
private theorem box30654_0_gram34_left_eq : splitChild? row30654Orientation.signs box30654_0_gram34_run0 0 0 6 8 (-73155953377515) false = box30654_0_gram34_left := by decide +kernel

private def box30654_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram34_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box30654_0_gram34_right : Option (Grid 12) := box30654_0_gram34_rightRows.map Grid.ofRows
private theorem box30654_0_gram34_right_eq : splitChild? row30654Orientation.signs box30654_0_gram34_run0 0 0 6 8 (-73155953377515) true = box30654_0_gram34_right := by decide +kernel

private def box30654_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram34_left.bind (run row30654Orientation.signs 19 0xa421213032b5a1653165618484768175715454a263b853a864a75287a786b586a58675868276))).map Grid.toRows)
private def box30654_0_gram35_run0 : Option (Grid 12) := box30654_0_gram35_run0Rows.map Grid.ofRows
private theorem box30654_0_gram35_run0_eq : (box30654_0_gram34_left.bind (run row30654Orientation.signs 19 0xa421213032b5a1653165618484768175715454a263b853a864a75287a786b586a58675868276)) = box30654_0_gram35_run0 := by decide +kernel

private theorem box30654_0_gram35_run : box30654_0_gram34_left.bind (run row30654Orientation.signs 19 0xa421213032b5a1653165618484768175715454a263b853a864a75287a786b586a58675868276) = box30654_0_gram35_run0 :=
  box30654_0_gram35_run0_eq

def box30654_0_gram35 : Tree 12 := .close 19 0xa421213032b5a1653165618484768175715454a263b853a864a75287a786b586a58675868276
private theorem box30654_0_gram35_checked : box30654_0_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram35_run (by decide +kernel)

private def box30654_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram34_right.bind (run row30654Orientation.signs 22 0xa2412130a16531656184847632b58175715454a263b864a742a75287a2b6b5a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_0_gram36_run0 : Option (Grid 12) := box30654_0_gram36_run0Rows.map Grid.ofRows
private theorem box30654_0_gram36_run0_eq : (box30654_0_gram34_right.bind (run row30654Orientation.signs 22 0xa2412130a16531656184847632b58175715454a263b864a742a75287a2b6b5a6ba86a786a5867586b8768276)) = box30654_0_gram36_run0 := by decide +kernel

private theorem box30654_0_gram36_run : box30654_0_gram34_right.bind (run row30654Orientation.signs 22 0xa2412130a16531656184847632b58175715454a263b864a742a75287a2b6b5a6ba86a786a5867586b8768276) = box30654_0_gram36_run0 :=
  box30654_0_gram36_run0_eq

def box30654_0_gram36 : Tree 12 := .close 22 0xa2412130a16531656184847632b58175715454a263b864a742a75287a2b6b5a6ba86a786a5867586b8768276
private theorem box30654_0_gram36_checked : box30654_0_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram36_run (by decide +kernel)

def box30654_0_gram34 : Tree 12 := .split 16 0xa4b9b3a9a3b6b4a6ba76a4b9b3a963b864a7a3b6b4a6a786ba76b876b2766472 6 8 (-73155953377515) box30654_0_gram35 box30654_0_gram36
private theorem box30654_0_gram34_checked : box30654_0_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram34_run box30654_0_gram34_left_eq box30654_0_gram34_right_eq box30654_0_gram35_checked box30654_0_gram36_checked

private def box30654_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram33_right.bind (run row30654Orientation.signs 14 0xa4b9b3a963a864b742b7a3b6ba76b46263b864b764a7ba86b876b276))).map Grid.toRows)
private def box30654_0_gram37_run0 : Option (Grid 12) := box30654_0_gram37_run0Rows.map Grid.ofRows
private theorem box30654_0_gram37_run0_eq : (box30654_0_gram33_right.bind (run row30654Orientation.signs 14 0xa4b9b3a963a864b742b7a3b6ba76b46263b864b764a7ba86b876b276)) = box30654_0_gram37_run0 := by decide +kernel

private theorem box30654_0_gram37_run : box30654_0_gram33_right.bind (run row30654Orientation.signs 14 0xa4b9b3a963a864b742b7a3b6ba76b46263b864b764a7ba86b876b276) = box30654_0_gram37_run0 :=
  box30654_0_gram37_run0_eq

private def box30654_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram37_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box30654_0_gram37_left : Option (Grid 12) := box30654_0_gram37_leftRows.map Grid.ofRows
private theorem box30654_0_gram37_left_eq : splitChild? row30654Orientation.signs box30654_0_gram37_run0 0 0 6 8 (-73155953377515) false = box30654_0_gram37_left := by decide +kernel

private def box30654_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram37_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box30654_0_gram37_right : Option (Grid 12) := box30654_0_gram37_rightRows.map Grid.ofRows
private theorem box30654_0_gram37_right_eq : splitChild? row30654Orientation.signs box30654_0_gram37_run0 0 0 6 8 (-73155953377515) true = box30654_0_gram37_right := by decide +kernel

private def box30654_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram37_left.bind (run row30654Orientation.signs 26 0x3210317571a421a4a16561847386847632b58175715454a263b853b853a864a742a75287a2b6b5a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_0_gram38_run0 : Option (Grid 12) := box30654_0_gram38_run0Rows.map Grid.ofRows
private theorem box30654_0_gram38_run0_eq : (box30654_0_gram37_left.bind (run row30654Orientation.signs 26 0x3210317571a421a4a16561847386847632b58175715454a263b853b853a864a742a75287a2b6b5a6ba86a786a5867586b8768276)) = box30654_0_gram38_run0 := by decide +kernel

private theorem box30654_0_gram38_run : box30654_0_gram37_left.bind (run row30654Orientation.signs 26 0x3210317571a421a4a16561847386847632b58175715454a263b853b853a864a742a75287a2b6b5a6ba86a786a5867586b8768276) = box30654_0_gram38_run0 :=
  box30654_0_gram38_run0_eq

def box30654_0_gram38 : Tree 12 := .close 26 0x3210317571a421a4a16561847386847632b58175715454a263b853b853a864a742a75287a2b6b5a6ba86a786a5867586b8768276
private theorem box30654_0_gram38_checked : box30654_0_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram38_run (by decide +kernel)

private def box30654_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram37_right.bind (run row30654Orientation.signs 32 0x8042425140512130317571a421a480b350b3b062a1522130847632b5a18581757154607354a27082a4b9b3a963b853b864a75287a3b6a2b6b5a6ba86a786a58675867386b8768276))).map Grid.toRows)
private def box30654_0_gram39_run0 : Option (Grid 12) := box30654_0_gram39_run0Rows.map Grid.ofRows
private theorem box30654_0_gram39_run0_eq : (box30654_0_gram37_right.bind (run row30654Orientation.signs 32 0x8042425140512130317571a421a480b350b3b062a1522130847632b5a18581757154607354a27082a4b9b3a963b853b864a75287a3b6a2b6b5a6ba86a786a58675867386b8768276)) = box30654_0_gram39_run0 := by decide +kernel

private def box30654_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram39_run0.bind (run row30654Orientation.signs 4 0x8042425140512130))).map Grid.toRows)
private def box30654_0_gram39_run32 : Option (Grid 12) := box30654_0_gram39_run32Rows.map Grid.ofRows
private theorem box30654_0_gram39_run32_eq : (box30654_0_gram39_run0.bind (run row30654Orientation.signs 4 0x8042425140512130)) = box30654_0_gram39_run32 := by decide +kernel

private theorem box30654_0_gram39_run : box30654_0_gram37_right.bind (run row30654Orientation.signs 36 0x8042425140512130317571a421a480b350b3b062a1522130847632b5a18581757154607354a27082a4b9b3a963b853b864a75287a3b6a2b6b5a6ba86a786a58675867386b8768276) = box30654_0_gram39_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0x8042425140512130317571a421a480b350b3b062a1522130847632b5a18581757154607354a27082a4b9b3a963b853b864a75287a3b6a2b6b5a6ba86a786a58675867386b8768276 box30654_0_gram39_run0_eq (box30654_0_gram39_run32_eq)

def box30654_0_gram39 : Tree 12 := .close 36 0x8042425140512130317571a421a480b350b3b062a1522130847632b5a18581757154607354a27082a4b9b3a963b853b864a75287a3b6a2b6b5a6ba86a786a58675867386b8768276
private theorem box30654_0_gram39_checked : box30654_0_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram37_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram39_run (by decide +kernel)

def box30654_0_gram37 : Tree 12 := .split 14 0xa4b9b3a963a864b742b7a3b6ba76b46263b864b764a7ba86b876b276 6 8 (-73155953377515) box30654_0_gram38 box30654_0_gram39
private theorem box30654_0_gram37_checked : box30654_0_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram37_run box30654_0_gram37_left_eq box30654_0_gram37_right_eq box30654_0_gram38_checked box30654_0_gram39_checked

def box30654_0_gram33 : Tree 12 := .split 6 0x63b863a864a782b675a6a586 6 7 (73155953377515) box30654_0_gram34 box30654_0_gram37
private theorem box30654_0_gram33_checked : box30654_0_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram33_run box30654_0_gram33_left_eq box30654_0_gram33_right_eq box30654_0_gram34_checked box30654_0_gram37_checked

def box30654_0_gram25 : Tree 12 := .split 2 0xba72b276 6 8 (-85065168438236) box30654_0_gram26 box30654_0_gram33
private theorem box30654_0_gram25_checked : box30654_0_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram25_run box30654_0_gram25_left_eq box30654_0_gram25_right_eq box30654_0_gram26_checked box30654_0_gram33_checked

private def box30654_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram24_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276))).map Grid.toRows)
private def box30654_0_gram40_run0 : Option (Grid 12) := box30654_0_gram40_run0Rows.map Grid.ofRows
private theorem box30654_0_gram40_run0_eq : (box30654_0_gram24_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276)) = box30654_0_gram40_run0 := by decide +kernel

private theorem box30654_0_gram40_run : box30654_0_gram24_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276) = box30654_0_gram40_run0 :=
  box30654_0_gram40_run0_eq

private def box30654_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram40_run0 0 0 6 8 (-85065168438236) false).map Grid.toRows)
private def box30654_0_gram40_left : Option (Grid 12) := box30654_0_gram40_leftRows.map Grid.ofRows
private theorem box30654_0_gram40_left_eq : splitChild? row30654Orientation.signs box30654_0_gram40_run0 0 0 6 8 (-85065168438236) false = box30654_0_gram40_left := by decide +kernel

private def box30654_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram40_run0 0 0 6 8 (-85065168438236) true).map Grid.toRows)
private def box30654_0_gram40_right : Option (Grid 12) := box30654_0_gram40_rightRows.map Grid.ofRows
private theorem box30654_0_gram40_right_eq : splitChild? row30654Orientation.signs box30654_0_gram40_run0 0 0 6 8 (-85065168438236) true = box30654_0_gram40_right := by decide +kernel

private def box30654_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram40_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_0_gram41_run0 : Option (Grid 12) := box30654_0_gram41_run0Rows.map Grid.ofRows
private theorem box30654_0_gram41_run0_eq : (box30654_0_gram40_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586)) = box30654_0_gram41_run0 := by decide +kernel

private theorem box30654_0_gram41_run : box30654_0_gram40_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586) = box30654_0_gram41_run0 :=
  box30654_0_gram41_run0_eq

private def box30654_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram41_run0 0 0 6 7 (96974383498957) false).map Grid.toRows)
private def box30654_0_gram41_left : Option (Grid 12) := box30654_0_gram41_leftRows.map Grid.ofRows
private theorem box30654_0_gram41_left_eq : splitChild? row30654Orientation.signs box30654_0_gram41_run0 0 0 6 7 (96974383498957) false = box30654_0_gram41_left := by decide +kernel

private def box30654_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram41_run0 0 0 6 7 (96974383498957) true).map Grid.toRows)
private def box30654_0_gram41_right : Option (Grid 12) := box30654_0_gram41_rightRows.map Grid.ofRows
private theorem box30654_0_gram41_right_eq : splitChild? row30654Orientation.signs box30654_0_gram41_run0 0 0 6 7 (96974383498957) true = box30654_0_gram41_right := by decide +kernel

private def box30654_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram41_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b476b276))).map Grid.toRows)
private def box30654_0_gram42_run0 : Option (Grid 12) := box30654_0_gram42_run0Rows.map Grid.ofRows
private theorem box30654_0_gram42_run0_eq : (box30654_0_gram41_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b476b276)) = box30654_0_gram42_run0 := by decide +kernel

private theorem box30654_0_gram42_run : box30654_0_gram41_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b476b276) = box30654_0_gram42_run0 :=
  box30654_0_gram42_run0_eq

private def box30654_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram42_run0 0 0 6 8 (-96974383498957) false).map Grid.toRows)
private def box30654_0_gram42_left : Option (Grid 12) := box30654_0_gram42_leftRows.map Grid.ofRows
private theorem box30654_0_gram42_left_eq : splitChild? row30654Orientation.signs box30654_0_gram42_run0 0 0 6 8 (-96974383498957) false = box30654_0_gram42_left := by decide +kernel

private def box30654_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram42_run0 0 0 6 8 (-96974383498957) true).map Grid.toRows)
private def box30654_0_gram42_right : Option (Grid 12) := box30654_0_gram42_rightRows.map Grid.ofRows
private theorem box30654_0_gram42_right_eq : splitChild? row30654Orientation.signs box30654_0_gram42_run0 0 0 6 8 (-96974383498957) true = box30654_0_gram42_right := by decide +kernel

private def box30654_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram42_left.bind (run row30654Orientation.signs 14 0xa4212130312032b631b5a175a165b174715463b8b5a675a654a6a586))).map Grid.toRows)
private def box30654_0_gram43_run0 : Option (Grid 12) := box30654_0_gram43_run0Rows.map Grid.ofRows
private theorem box30654_0_gram43_run0_eq : (box30654_0_gram42_left.bind (run row30654Orientation.signs 14 0xa4212130312032b631b5a175a165b174715463b8b5a675a654a6a586)) = box30654_0_gram43_run0 := by decide +kernel

private theorem box30654_0_gram43_run : box30654_0_gram42_left.bind (run row30654Orientation.signs 14 0xa4212130312032b631b5a175a165b174715463b8b5a675a654a6a586) = box30654_0_gram43_run0 :=
  box30654_0_gram43_run0_eq

def box30654_0_gram43 : Tree 12 := .close 14 0xa4212130312032b631b5a175a165b174715463b8b5a675a654a6a586
private theorem box30654_0_gram43_checked : box30654_0_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram43_run (by decide +kernel)

private def box30654_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram42_right.bind (run row30654Orientation.signs 18 0xa241a4212130312032b631b5a175a165b174715463a853a8b5a675a654a6a786a5867586))).map Grid.toRows)
private def box30654_0_gram44_run0 : Option (Grid 12) := box30654_0_gram44_run0Rows.map Grid.ofRows
private theorem box30654_0_gram44_run0_eq : (box30654_0_gram42_right.bind (run row30654Orientation.signs 18 0xa241a4212130312032b631b5a175a165b174715463a853a8b5a675a654a6a786a5867586)) = box30654_0_gram44_run0 := by decide +kernel

private theorem box30654_0_gram44_run : box30654_0_gram42_right.bind (run row30654Orientation.signs 18 0xa241a4212130312032b631b5a175a165b174715463a853a8b5a675a654a6a786a5867586) = box30654_0_gram44_run0 :=
  box30654_0_gram44_run0_eq

def box30654_0_gram44 : Tree 12 := .close 18 0xa241a4212130312032b631b5a175a165b174715463a853a8b5a675a654a6a786a5867586
private theorem box30654_0_gram44_checked : box30654_0_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram44_run (by decide +kernel)

def box30654_0_gram42 : Tree 12 := .split 8 0xa4b9b3a964b742b7a2b6ba76b476b276 6 8 (-96974383498957) box30654_0_gram43 box30654_0_gram44
private theorem box30654_0_gram42_checked : box30654_0_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram42_run box30654_0_gram42_left_eq box30654_0_gram42_right_eq box30654_0_gram43_checked box30654_0_gram44_checked

private def box30654_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram41_right.bind (run row30654Orientation.signs 23 0x5341312054a621a42130438732b68476a16561433120a4b9b3a964b742b74387a2b632b67386ba76b4768476b276))).map Grid.toRows)
private def box30654_0_gram45_run0 : Option (Grid 12) := box30654_0_gram45_run0Rows.map Grid.ofRows
private theorem box30654_0_gram45_run0_eq : (box30654_0_gram41_right.bind (run row30654Orientation.signs 23 0x5341312054a621a42130438732b68476a16561433120a4b9b3a964b742b74387a2b632b67386ba76b4768476b276)) = box30654_0_gram45_run0 := by decide +kernel

private theorem box30654_0_gram45_run : box30654_0_gram41_right.bind (run row30654Orientation.signs 23 0x5341312054a621a42130438732b68476a16561433120a4b9b3a964b742b74387a2b632b67386ba76b4768476b276) = box30654_0_gram45_run0 :=
  box30654_0_gram45_run0_eq

def box30654_0_gram45 : Tree 12 := .close 23 0x5341312054a621a42130438732b68476a16561433120a4b9b3a964b742b74387a2b632b67386ba76b4768476b276
private theorem box30654_0_gram45_checked : box30654_0_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram45_run (by decide +kernel)

def box30654_0_gram41 : Tree 12 := .split 8 0x213032b663a853a8a36563b863a8a586 6 7 (96974383498957) box30654_0_gram42 box30654_0_gram45
private theorem box30654_0_gram41_checked : box30654_0_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram41_run box30654_0_gram41_left_eq box30654_0_gram41_right_eq box30654_0_gram42_checked box30654_0_gram45_checked

private def box30654_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram40_right.bind (run row30654Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box30654_0_gram46_run0 : Option (Grid 12) := box30654_0_gram46_run0Rows.map Grid.ofRows
private theorem box30654_0_gram46_run0_eq : (box30654_0_gram40_right.bind (run row30654Orientation.signs 1 0x82b6)) = box30654_0_gram46_run0 := by decide +kernel

private theorem box30654_0_gram46_run : box30654_0_gram40_right.bind (run row30654Orientation.signs 1 0x82b6) = box30654_0_gram46_run0 :=
  box30654_0_gram46_run0_eq

private def box30654_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram46_run0 0 0 6 7 (96974383498957) false).map Grid.toRows)
private def box30654_0_gram46_left : Option (Grid 12) := box30654_0_gram46_leftRows.map Grid.ofRows
private theorem box30654_0_gram46_left_eq : splitChild? row30654Orientation.signs box30654_0_gram46_run0 0 0 6 7 (96974383498957) false = box30654_0_gram46_left := by decide +kernel

private def box30654_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram46_run0 0 0 6 7 (96974383498957) true).map Grid.toRows)
private def box30654_0_gram46_right : Option (Grid 12) := box30654_0_gram46_rightRows.map Grid.ofRows
private theorem box30654_0_gram46_right_eq : splitChild? row30654Orientation.signs box30654_0_gram46_run0 0 0 6 7 (96974383498957) true = box30654_0_gram46_right := by decide +kernel

private def box30654_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram46_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b6b3a9a3b6ba7673b863b863a842b7a786b876b276))).map Grid.toRows)
private def box30654_0_gram47_run0 : Option (Grid 12) := box30654_0_gram47_run0Rows.map Grid.ofRows
private theorem box30654_0_gram47_run0_eq : (box30654_0_gram46_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b6b3a9a3b6ba7673b863b863a842b7a786b876b276)) = box30654_0_gram47_run0 := by decide +kernel

private theorem box30654_0_gram47_run : box30654_0_gram46_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b6b3a9a3b6ba7673b863b863a842b7a786b876b276) = box30654_0_gram47_run0 :=
  box30654_0_gram47_run0_eq

private def box30654_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram47_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box30654_0_gram47_left : Option (Grid 12) := box30654_0_gram47_leftRows.map Grid.ofRows
private theorem box30654_0_gram47_left_eq : splitChild? row30654Orientation.signs box30654_0_gram47_run0 0 0 6 8 (-73155953377515) false = box30654_0_gram47_left := by decide +kernel

private def box30654_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram47_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box30654_0_gram47_right : Option (Grid 12) := box30654_0_gram47_rightRows.map Grid.ofRows
private theorem box30654_0_gram47_right_eq : splitChild? row30654Orientation.signs box30654_0_gram47_run0 0 0 6 8 (-73155953377515) true = box30654_0_gram47_right := by decide +kernel

private def box30654_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram47_left.bind (run row30654Orientation.signs 16 0x8042405154a6847680b350b3b082b0728032703232b882b6a5867386b8768276))).map Grid.toRows)
private def box30654_0_gram48_run0 : Option (Grid 12) := box30654_0_gram48_run0Rows.map Grid.ofRows
private theorem box30654_0_gram48_run0_eq : (box30654_0_gram47_left.bind (run row30654Orientation.signs 16 0x8042405154a6847680b350b3b082b0728032703232b882b6a5867386b8768276)) = box30654_0_gram48_run0 := by decide +kernel

private theorem box30654_0_gram48_run : box30654_0_gram47_left.bind (run row30654Orientation.signs 16 0x8042405154a6847680b350b3b082b0728032703232b882b6a5867386b8768276) = box30654_0_gram48_run0 :=
  box30654_0_gram48_run0_eq

def box30654_0_gram48 : Tree 12 := .close 16 0x8042405154a6847680b350b3b082b0728032703232b882b6a5867386b8768276
private theorem box30654_0_gram48_checked : box30654_0_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram48_run (by decide +kernel)

private def box30654_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram47_right.bind (run row30654Orientation.signs 19 0x80424051847680b350b354a2b082b07280327032a4b932b864a7a2b682b673865286b8768276))).map Grid.toRows)
private def box30654_0_gram49_run0 : Option (Grid 12) := box30654_0_gram49_run0Rows.map Grid.ofRows
private theorem box30654_0_gram49_run0_eq : (box30654_0_gram47_right.bind (run row30654Orientation.signs 19 0x80424051847680b350b354a2b082b07280327032a4b932b864a7a2b682b673865286b8768276)) = box30654_0_gram49_run0 := by decide +kernel

private theorem box30654_0_gram49_run : box30654_0_gram47_right.bind (run row30654Orientation.signs 19 0x80424051847680b350b354a2b082b07280327032a4b932b864a7a2b682b673865286b8768276) = box30654_0_gram49_run0 :=
  box30654_0_gram49_run0_eq

def box30654_0_gram49 : Tree 12 := .close 19 0x80424051847680b350b354a2b082b07280327032a4b932b864a7a2b682b673865286b8768276
private theorem box30654_0_gram49_checked : box30654_0_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram49_run (by decide +kernel)

def box30654_0_gram47 : Tree 12 := .split 13 0xb3a963a8a3b6b3a9a3b6ba7673b863b863a842b7a786b876b276 6 8 (-73155953377515) box30654_0_gram48 box30654_0_gram49
private theorem box30654_0_gram47_checked : box30654_0_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram47_run box30654_0_gram47_left_eq box30654_0_gram47_right_eq box30654_0_gram48_checked box30654_0_gram49_checked

private def box30654_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram46_right.bind (run row30654Orientation.signs 8 0xb3a9a3b6ba7663b863a842b7a786b276))).map Grid.toRows)
private def box30654_0_gram50_run0 : Option (Grid 12) := box30654_0_gram50_run0Rows.map Grid.ofRows
private theorem box30654_0_gram50_run0_eq : (box30654_0_gram46_right.bind (run row30654Orientation.signs 8 0xb3a9a3b6ba7663b863a842b7a786b276)) = box30654_0_gram50_run0 := by decide +kernel

private theorem box30654_0_gram50_run : box30654_0_gram46_right.bind (run row30654Orientation.signs 8 0xb3a9a3b6ba7663b863a842b7a786b276) = box30654_0_gram50_run0 :=
  box30654_0_gram50_run0_eq

private def box30654_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram50_run0 0 0 6 8 (-73155953377515) false).map Grid.toRows)
private def box30654_0_gram50_left : Option (Grid 12) := box30654_0_gram50_leftRows.map Grid.ofRows
private theorem box30654_0_gram50_left_eq : splitChild? row30654Orientation.signs box30654_0_gram50_run0 0 0 6 8 (-73155953377515) false = box30654_0_gram50_left := by decide +kernel

private def box30654_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram50_run0 0 0 6 8 (-73155953377515) true).map Grid.toRows)
private def box30654_0_gram50_right : Option (Grid 12) := box30654_0_gram50_rightRows.map Grid.ofRows
private theorem box30654_0_gram50_right_eq : splitChild? row30654Orientation.signs box30654_0_gram50_run0 0 0 6 8 (-73155953377515) true = box30654_0_gram50_right := by decide +kernel

private def box30654_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram50_left.bind (run row30654Orientation.signs 19 0x80424051504154a6847680b350b3b082b0727042803232b853a864a782b6b586a586b8768276))).map Grid.toRows)
private def box30654_0_gram51_run0 : Option (Grid 12) := box30654_0_gram51_run0Rows.map Grid.ofRows
private theorem box30654_0_gram51_run0_eq : (box30654_0_gram50_left.bind (run row30654Orientation.signs 19 0x80424051504154a6847680b350b3b082b0727042803232b853a864a782b6b586a586b8768276)) = box30654_0_gram51_run0 := by decide +kernel

private theorem box30654_0_gram51_run : box30654_0_gram50_left.bind (run row30654Orientation.signs 19 0x80424051504154a6847680b350b3b082b0727042803232b853a864a782b6b586a586b8768276) = box30654_0_gram51_run0 :=
  box30654_0_gram51_run0_eq

def box30654_0_gram51 : Tree 12 := .close 19 0x80424051504154a6847680b350b3b082b0727042803232b853a864a782b6b586a586b8768276
private theorem box30654_0_gram51_checked : box30654_0_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram51_run (by decide +kernel)

private def box30654_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram50_right.bind (run row30654Orientation.signs 19 0x8042405154a6847680b350b3b082b07280327032a4b973b832b864a7a786a5867386b8768276))).map Grid.toRows)
private def box30654_0_gram52_run0 : Option (Grid 12) := box30654_0_gram52_run0Rows.map Grid.ofRows
private theorem box30654_0_gram52_run0_eq : (box30654_0_gram50_right.bind (run row30654Orientation.signs 19 0x8042405154a6847680b350b3b082b07280327032a4b973b832b864a7a786a5867386b8768276)) = box30654_0_gram52_run0 := by decide +kernel

private theorem box30654_0_gram52_run : box30654_0_gram50_right.bind (run row30654Orientation.signs 19 0x8042405154a6847680b350b3b082b07280327032a4b973b832b864a7a786a5867386b8768276) = box30654_0_gram52_run0 :=
  box30654_0_gram52_run0_eq

def box30654_0_gram52 : Tree 12 := .close 19 0x8042405154a6847680b350b3b082b07280327032a4b973b832b864a7a786a5867386b8768276
private theorem box30654_0_gram52_checked : box30654_0_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram52_run (by decide +kernel)

def box30654_0_gram50 : Tree 12 := .split 8 0xb3a9a3b6ba7663b863a842b7a786b276 6 8 (-73155953377515) box30654_0_gram51 box30654_0_gram52
private theorem box30654_0_gram50_checked : box30654_0_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram50_run box30654_0_gram50_left_eq box30654_0_gram50_right_eq box30654_0_gram51_checked box30654_0_gram52_checked

def box30654_0_gram46 : Tree 12 := .split 1 0x82b6 6 7 (96974383498957) box30654_0_gram47 box30654_0_gram50
private theorem box30654_0_gram46_checked : box30654_0_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram46_run box30654_0_gram46_left_eq box30654_0_gram46_right_eq box30654_0_gram47_checked box30654_0_gram50_checked

def box30654_0_gram40 : Tree 12 := .split 6 0x64b7ba72b46264b764a7b276 6 8 (-85065168438236) box30654_0_gram41 box30654_0_gram46
private theorem box30654_0_gram40_checked : box30654_0_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram40_run box30654_0_gram40_left_eq box30654_0_gram40_right_eq box30654_0_gram41_checked box30654_0_gram46_checked

def box30654_0_gram24 : Tree 12 := .split 0 0x0 6 7 (85065168438236) box30654_0_gram25 box30654_0_gram40
private theorem box30654_0_gram24_checked : box30654_0_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram24_run box30654_0_gram24_left_eq box30654_0_gram24_right_eq box30654_0_gram25_checked box30654_0_gram40_checked

private def box30654_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram23_right.bind (run row30654Orientation.signs 21 0xa4b963b8b4a6a58686a5a58686a564b782b675a6b4a6ba86a58686a564b764a7a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_0_gram53_run0 : Option (Grid 12) := box30654_0_gram53_run0Rows.map Grid.ofRows
private theorem box30654_0_gram53_run0_eq : (box30654_0_gram23_right.bind (run row30654Orientation.signs 21 0xa4b963b8b4a6a58686a5a58686a564b782b675a6b4a6ba86a58686a564b764a7a58686a5ba85a5866385)) = box30654_0_gram53_run0 := by decide +kernel

private theorem box30654_0_gram53_run : box30654_0_gram23_right.bind (run row30654Orientation.signs 21 0xa4b963b8b4a6a58686a5a58686a564b782b675a6b4a6ba86a58686a564b764a7a58686a5ba85a5866385) = box30654_0_gram53_run0 :=
  box30654_0_gram53_run0_eq

private def box30654_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram53_run0 0 0 6 7 (85065168438236) false).map Grid.toRows)
private def box30654_0_gram53_left : Option (Grid 12) := box30654_0_gram53_leftRows.map Grid.ofRows
private theorem box30654_0_gram53_left_eq : splitChild? row30654Orientation.signs box30654_0_gram53_run0 0 0 6 7 (85065168438236) false = box30654_0_gram53_left := by decide +kernel

private def box30654_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram53_run0 0 0 6 7 (85065168438236) true).map Grid.toRows)
private def box30654_0_gram53_right : Option (Grid 12) := box30654_0_gram53_rightRows.map Grid.ofRows
private theorem box30654_0_gram53_right_eq : splitChild? row30654Orientation.signs box30654_0_gram53_run0 0 0 6 7 (85065168438236) true = box30654_0_gram53_right := by decide +kernel

private def box30654_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram53_left.bind (run row30654Orientation.signs 29 0x21a5a17471a2a152a1424251213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6b4a6ba86a786a58675867386b876b276827686a5a365))).map Grid.toRows)
private def box30654_0_gram54_run0 : Option (Grid 12) := box30654_0_gram54_run0Rows.map Grid.ofRows
private theorem box30654_0_gram54_run0_eq : (box30654_0_gram53_left.bind (run row30654Orientation.signs 29 0x21a5a17471a2a152a1424251213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6b4a6ba86a786a58675867386b876b276827686a5a365)) = box30654_0_gram54_run0 := by decide +kernel

private theorem box30654_0_gram54_run : box30654_0_gram53_left.bind (run row30654Orientation.signs 29 0x21a5a17471a2a152a1424251213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6b4a6ba86a786a58675867386b876b276827686a5a365) = box30654_0_gram54_run0 :=
  box30654_0_gram54_run0_eq

def box30654_0_gram54 : Tree 12 := .close 29 0x21a5a17471a2a152a1424251213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6b4a6ba86a786a58675867386b876b276827686a5a365
private theorem box30654_0_gram54_checked : box30654_0_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram54_run (by decide +kernel)

private def box30654_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram53_right.bind (run row30654Orientation.signs 24 0xa2412130312032b5a1753175715454a2a4b9b3a953b842b7a2b6b5a6b4a6ba86758673865286b876b276827686a5a365))).map Grid.toRows)
private def box30654_0_gram55_run0 : Option (Grid 12) := box30654_0_gram55_run0Rows.map Grid.ofRows
private theorem box30654_0_gram55_run0_eq : (box30654_0_gram53_right.bind (run row30654Orientation.signs 24 0xa2412130312032b5a1753175715454a2a4b9b3a953b842b7a2b6b5a6b4a6ba86758673865286b876b276827686a5a365)) = box30654_0_gram55_run0 := by decide +kernel

private theorem box30654_0_gram55_run : box30654_0_gram53_right.bind (run row30654Orientation.signs 24 0xa2412130312032b5a1753175715454a2a4b9b3a953b842b7a2b6b5a6b4a6ba86758673865286b876b276827686a5a365) = box30654_0_gram55_run0 :=
  box30654_0_gram55_run0_eq

def box30654_0_gram55 : Tree 12 := .close 24 0xa2412130312032b5a1753175715454a2a4b9b3a953b842b7a2b6b5a6b4a6ba86758673865286b876b276827686a5a365
private theorem box30654_0_gram55_checked : box30654_0_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram55_run (by decide +kernel)

def box30654_0_gram53 : Tree 12 := .split 21 0xa4b963b8b4a6a58686a5a58686a564b782b675a6b4a6ba86a58686a564b764a7a58686a5ba85a5866385 6 7 (85065168438236) box30654_0_gram54 box30654_0_gram55
private theorem box30654_0_gram53_checked : box30654_0_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram53_run box30654_0_gram53_left_eq box30654_0_gram53_right_eq box30654_0_gram54_checked box30654_0_gram55_checked

def box30654_0_gram23 : Tree 12 := .split 1 0xb276 6 8 (-61246738316794) box30654_0_gram24 box30654_0_gram53
private theorem box30654_0_gram23_checked : box30654_0_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram23_run box30654_0_gram23_left_eq box30654_0_gram23_right_eq box30654_0_gram24_checked box30654_0_gram53_checked

def box30654_0_gram17 : Tree 12 := .split 0 0x0 6 7 (61246738316794) box30654_0_gram18 box30654_0_gram23
theorem box30654_0_gram17_checked : box30654_0_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram17_run box30654_0_gram17_left_eq box30654_0_gram17_right_eq box30654_0_gram18_checked box30654_0_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
