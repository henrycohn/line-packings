module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

/-! # Gram checks for row 29675 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram4_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_6_gram5_run0 : Option (Grid 12) := box29675_6_gram5_run0Rows.map Grid.ofRows
private theorem box29675_6_gram5_run0_eq : (box29675_6_gram4_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_6_gram5_run0 := by decide +kernel

private theorem box29675_6_gram5_run : box29675_6_gram4_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_6_gram5_run0 :=
  box29675_6_gram5_run0_eq

private def box29675_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram5_run0 0 0 1 8 (-66641564686245) false).map Grid.toRows)
private def box29675_6_gram5_left : Option (Grid 12) := box29675_6_gram5_leftRows.map Grid.ofRows
private theorem box29675_6_gram5_left_eq : splitChild? row29675Orientation.signs box29675_6_gram5_run0 0 0 1 8 (-66641564686245) false = box29675_6_gram5_left := by decide +kernel

private def box29675_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram5_run0 0 0 1 8 (-66641564686245) true).map Grid.toRows)
private def box29675_6_gram5_right : Option (Grid 12) := box29675_6_gram5_rightRows.map Grid.ofRows
private theorem box29675_6_gram5_right_eq : splitChild? row29675Orientation.signs box29675_6_gram5_run0 0 0 1 8 (-66641564686245) true = box29675_6_gram5_right := by decide +kernel

private def box29675_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891))).map Grid.toRows)
private def box29675_6_gram6_run0 : Option (Grid 12) := box29675_6_gram6_run0Rows.map Grid.ofRows
private theorem box29675_6_gram6_run0_eq : (box29675_6_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891)) = box29675_6_gram6_run0 := by decide +kernel

private theorem box29675_6_gram6_run : box29675_6_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891) = box29675_6_gram6_run0 :=
  box29675_6_gram6_run0_eq

private def box29675_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram6_run0 0 0 0 8 (69907557819072) false).map Grid.toRows)
private def box29675_6_gram6_left : Option (Grid 12) := box29675_6_gram6_leftRows.map Grid.ofRows
private theorem box29675_6_gram6_left_eq : splitChild? row29675Orientation.signs box29675_6_gram6_run0 0 0 0 8 (69907557819072) false = box29675_6_gram6_left := by decide +kernel

private def box29675_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram6_run0 0 0 0 8 (69907557819072) true).map Grid.toRows)
private def box29675_6_gram6_right : Option (Grid 12) := box29675_6_gram6_rightRows.map Grid.ofRows
private theorem box29675_6_gram6_right_eq : splitChild? row29675Orientation.signs box29675_6_gram6_run0 0 0 0 8 (69907557819072) true = box29675_6_gram6_right := by decide +kernel

private def box29675_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram6_left.bind (run row29675Orientation.signs 5 0x87107184708287408720))).map Grid.toRows)
private def box29675_6_gram7_run0 : Option (Grid 12) := box29675_6_gram7_run0Rows.map Grid.ofRows
private theorem box29675_6_gram7_run0_eq : (box29675_6_gram6_left.bind (run row29675Orientation.signs 5 0x87107184708287408720)) = box29675_6_gram7_run0 := by decide +kernel

private theorem box29675_6_gram7_run : box29675_6_gram6_left.bind (run row29675Orientation.signs 5 0x87107184708287408720) = box29675_6_gram7_run0 :=
  box29675_6_gram7_run0_eq

def box29675_6_gram7 : Tree 12 := .close 5 0x87107184708287408720
private theorem box29675_6_gram7_checked : box29675_6_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram7_run (by decide +kernel)

private theorem box29675_6_gram8_run : box29675_6_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_6_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_6_gram6_right

private def box29675_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram6_right 0 0 1 8 (-89930292986378) false).map Grid.toRows)
private def box29675_6_gram8_left : Option (Grid 12) := box29675_6_gram8_leftRows.map Grid.ofRows
private theorem box29675_6_gram8_left_eq : splitChild? row29675Orientation.signs box29675_6_gram6_right 0 0 1 8 (-89930292986378) false = box29675_6_gram8_left := by decide +kernel

private def box29675_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram6_right 0 0 1 8 (-89930292986378) true).map Grid.toRows)
private def box29675_6_gram8_right : Option (Grid 12) := box29675_6_gram8_rightRows.map Grid.ofRows
private theorem box29675_6_gram8_right_eq : splitChild? row29675Orientation.signs box29675_6_gram6_right 0 0 1 8 (-89930292986378) true = box29675_6_gram8_right := by decide +kernel

private def box29675_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram8_left.bind (run row29675Orientation.signs 7 0xa940b485b185b891548192819081))).map Grid.toRows)
private def box29675_6_gram9_run0 : Option (Grid 12) := box29675_6_gram9_run0Rows.map Grid.ofRows
private theorem box29675_6_gram9_run0_eq : (box29675_6_gram8_left.bind (run row29675Orientation.signs 7 0xa940b485b185b891548192819081)) = box29675_6_gram9_run0 := by decide +kernel

private theorem box29675_6_gram9_run : box29675_6_gram8_left.bind (run row29675Orientation.signs 7 0xa940b485b185b891548192819081) = box29675_6_gram9_run0 :=
  box29675_6_gram9_run0_eq

private def box29675_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram9_run0 0 0 0 8 (92600923087172) false).map Grid.toRows)
private def box29675_6_gram9_left : Option (Grid 12) := box29675_6_gram9_leftRows.map Grid.ofRows
private theorem box29675_6_gram9_left_eq : splitChild? row29675Orientation.signs box29675_6_gram9_run0 0 0 0 8 (92600923087172) false = box29675_6_gram9_left := by decide +kernel

private def box29675_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram9_run0 0 0 0 8 (92600923087172) true).map Grid.toRows)
private def box29675_6_gram9_right : Option (Grid 12) := box29675_6_gram9_rightRows.map Grid.ofRows
private theorem box29675_6_gram9_right_eq : splitChild? row29675Orientation.signs box29675_6_gram9_run0 0 0 0 8 (92600923087172) true = box29675_6_gram9_right := by decide +kernel

private def box29675_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram9_left.bind (run row29675Orientation.signs 32 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b09497a390717680ba40a940b09497a3b06273529781907173107584718497a36082867273527680a470872073106087758471849782708276803280874087208310))).map Grid.toRows)
private def box29675_6_gram10_run0 : Option (Grid 12) := box29675_6_gram10_run0Rows.map Grid.ofRows
private theorem box29675_6_gram10_run0_eq : (box29675_6_gram9_left.bind (run row29675Orientation.signs 32 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b09497a390717680ba40a940b09497a3b06273529781907173107584718497a36082867273527680a470872073106087758471849782708276803280874087208310)) = box29675_6_gram10_run0 := by decide +kernel

private def box29675_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram10_run0.bind (run row29675Orientation.signs 32 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b094))).map Grid.toRows)
private def box29675_6_gram10_run32 : Option (Grid 12) := box29675_6_gram10_run32Rows.map Grid.ofRows
private theorem box29675_6_gram10_run32_eq : (box29675_6_gram10_run0.bind (run row29675Orientation.signs 32 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b094)) = box29675_6_gram10_run32 := by decide +kernel

private theorem box29675_6_gram10_run : box29675_6_gram9_left.bind (run row29675Orientation.signs 64 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b09497a390717680ba40a940b09497a3b06273529781907173107584718497a36082867273527680a470872073106087758471849782708276803280874087208310) = box29675_6_gram10_run32 :=
  run_from_eq row29675Orientation.signs 32 32 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b09497a390717680ba40a940b09497a3b06273529781907173107584718497a36082867273527680a470872073106087758471849782708276803280874087208310 box29675_6_gram10_run0_eq (box29675_6_gram10_run32_eq)

def box29675_6_gram10 : Tree 12 := .close 64 0x521021b750b7b7a6b185b094907497b1b891b791b281b871ba40b7a6b485b185b094907497b1b791b781b871ba402130b098b7a6b485b185b871ba40b7a6b09497a390717680ba40a940b09497a3b06273529781907173107584718497a36082867273527680a470872073106087758471849782708276803280874087208310
private theorem box29675_6_gram10_checked : box29675_6_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram10_run (by decide +kernel)

private def box29675_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram9_right.bind (run row29675Orientation.signs 6 0xb7a6ba40b094908176808740))).map Grid.toRows)
private def box29675_6_gram11_run0 : Option (Grid 12) := box29675_6_gram11_run0Rows.map Grid.ofRows
private theorem box29675_6_gram11_run0_eq : (box29675_6_gram9_right.bind (run row29675Orientation.signs 6 0xb7a6ba40b094908176808740)) = box29675_6_gram11_run0 := by decide +kernel

private theorem box29675_6_gram11_run : box29675_6_gram9_right.bind (run row29675Orientation.signs 6 0xb7a6ba40b094908176808740) = box29675_6_gram11_run0 :=
  box29675_6_gram11_run0_eq

private def box29675_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram11_run0 0 0 1 8 (-101574657136445) false).map Grid.toRows)
private def box29675_6_gram11_left : Option (Grid 12) := box29675_6_gram11_leftRows.map Grid.ofRows
private theorem box29675_6_gram11_left_eq : splitChild? row29675Orientation.signs box29675_6_gram11_run0 0 0 1 8 (-101574657136445) false = box29675_6_gram11_left := by decide +kernel

private def box29675_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram11_run0 0 0 1 8 (-101574657136445) true).map Grid.toRows)
private def box29675_6_gram11_right : Option (Grid 12) := box29675_6_gram11_rightRows.map Grid.ofRows
private theorem box29675_6_gram11_right_eq : splitChild? row29675Orientation.signs box29675_6_gram11_run0 0 0 1 8 (-101574657136445) true = box29675_6_gram11_right := by decide +kernel

private def box29675_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram11_left.bind (run row29675Orientation.signs 27 0xb4a0a470b075b0947562b052b781b851b45150414031b7a04350ba407540b185b094758471846583b891548143819081508187218310))).map Grid.toRows)
private def box29675_6_gram12_run0 : Option (Grid 12) := box29675_6_gram12_run0Rows.map Grid.ofRows
private theorem box29675_6_gram12_run0_eq : (box29675_6_gram11_left.bind (run row29675Orientation.signs 27 0xb4a0a470b075b0947562b052b781b851b45150414031b7a04350ba407540b185b094758471846583b891548143819081508187218310)) = box29675_6_gram12_run0 := by decide +kernel

private theorem box29675_6_gram12_run : box29675_6_gram11_left.bind (run row29675Orientation.signs 27 0xb4a0a470b075b0947562b052b781b851b45150414031b7a04350ba407540b185b094758471846583b891548143819081508187218310) = box29675_6_gram12_run0 :=
  box29675_6_gram12_run0_eq

def box29675_6_gram12 : Tree 12 := .close 27 0xb4a0a470b075b0947562b052b781b851b45150414031b7a04350ba407540b185b094758471846583b891548143819081508187218310
private theorem box29675_6_gram12_checked : box29675_6_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram12_run (by decide +kernel)

private def box29675_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851))).map Grid.toRows)
private def box29675_6_gram13_run0 : Option (Grid 12) := box29675_6_gram13_run0Rows.map Grid.ofRows
private theorem box29675_6_gram13_run0_eq : (box29675_6_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851)) = box29675_6_gram13_run0 := by decide +kernel

private theorem box29675_6_gram13_run : box29675_6_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851) = box29675_6_gram13_run0 :=
  box29675_6_gram13_run0_eq

private def box29675_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram13_run0 0 0 0 8 (103947605721222) false).map Grid.toRows)
private def box29675_6_gram13_left : Option (Grid 12) := box29675_6_gram13_leftRows.map Grid.ofRows
private theorem box29675_6_gram13_left_eq : splitChild? row29675Orientation.signs box29675_6_gram13_run0 0 0 0 8 (103947605721222) false = box29675_6_gram13_left := by decide +kernel

private def box29675_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram13_run0 0 0 0 8 (103947605721222) true).map Grid.toRows)
private def box29675_6_gram13_right : Option (Grid 12) := box29675_6_gram13_rightRows.map Grid.ofRows
private theorem box29675_6_gram13_right_eq : splitChild? row29675Orientation.signs box29675_6_gram13_run0 0 0 0 8 (103947605721222) true = box29675_6_gram13_right := by decide +kernel

private def box29675_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram13_left.bind (run row29675Orientation.signs 32 0xa0b4b094b074b470b740b485b891b781b081b871b7a6b185b891b871ba408740b485b185b0947184b871403176808720b7a671847082608243817680874087208310))).map Grid.toRows)
private def box29675_6_gram14_run0 : Option (Grid 12) := box29675_6_gram14_run0Rows.map Grid.ofRows
private theorem box29675_6_gram14_run0_eq : (box29675_6_gram13_left.bind (run row29675Orientation.signs 32 0xa0b4b094b074b470b740b485b891b781b081b871b7a6b185b891b871ba408740b485b185b0947184b871403176808720b7a671847082608243817680874087208310)) = box29675_6_gram14_run0 := by decide +kernel

private def box29675_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram14_run0.bind (run row29675Orientation.signs 1 0xa0b4))).map Grid.toRows)
private def box29675_6_gram14_run32 : Option (Grid 12) := box29675_6_gram14_run32Rows.map Grid.ofRows
private theorem box29675_6_gram14_run32_eq : (box29675_6_gram14_run0.bind (run row29675Orientation.signs 1 0xa0b4)) = box29675_6_gram14_run32 := by decide +kernel

private theorem box29675_6_gram14_run : box29675_6_gram13_left.bind (run row29675Orientation.signs 33 0xa0b4b094b074b470b740b485b891b781b081b871b7a6b185b891b871ba408740b485b185b0947184b871403176808720b7a671847082608243817680874087208310) = box29675_6_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0xa0b4b094b074b470b740b485b891b781b081b871b7a6b185b891b871ba408740b485b185b0947184b871403176808720b7a671847082608243817680874087208310 box29675_6_gram14_run0_eq (box29675_6_gram14_run32_eq)

def box29675_6_gram14 : Tree 12 := .close 33 0xa0b4b094b074b470b740b485b891b781b081b871b7a6b185b891b871ba408740b485b185b0947184b871403176808720b7a671847082608243817680874087208310
private theorem box29675_6_gram14_checked : box29675_6_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram14_run (by decide +kernel)

private def box29675_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram13_right.bind (run row29675Orientation.signs 32 0xb75275b0b7a0b280b870b740b075b78175a0a5407540a5b6b7a671846572b05250317680ba408740b09452835341403175846532438190815081328087408310))).map Grid.toRows)
private def box29675_6_gram15_run0 : Option (Grid 12) := box29675_6_gram15_run0Rows.map Grid.ofRows
private theorem box29675_6_gram15_run0_eq : (box29675_6_gram13_right.bind (run row29675Orientation.signs 32 0xb75275b0b7a0b280b870b740b075b78175a0a5407540a5b6b7a671846572b05250317680ba408740b09452835341403175846532438190815081328087408310)) = box29675_6_gram15_run0 := by decide +kernel

private theorem box29675_6_gram15_run : box29675_6_gram13_right.bind (run row29675Orientation.signs 32 0xb75275b0b7a0b280b870b740b075b78175a0a5407540a5b6b7a671846572b05250317680ba408740b09452835341403175846532438190815081328087408310) = box29675_6_gram15_run0 :=
  box29675_6_gram15_run0_eq

def box29675_6_gram15 : Tree 12 := .close 32 0xb75275b0b7a0b280b870b740b075b78175a0a5407540a5b6b7a671846572b05250317680ba408740b09452835341403175846532438190815081328087408310
private theorem box29675_6_gram15_checked : box29675_6_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram15_run (by decide +kernel)

def box29675_6_gram13 : Tree 12 := .split 8 0xba4040314350b485548143815081b851 0 8 (103947605721222) box29675_6_gram14 box29675_6_gram15
private theorem box29675_6_gram13_checked : box29675_6_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram13_run box29675_6_gram13_left_eq box29675_6_gram13_right_eq box29675_6_gram14_checked box29675_6_gram15_checked

def box29675_6_gram11 : Tree 12 := .split 6 0xb7a6ba40b094908176808740 1 8 (-101574657136445) box29675_6_gram12 box29675_6_gram13
private theorem box29675_6_gram11_checked : box29675_6_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram11_run box29675_6_gram11_left_eq box29675_6_gram11_right_eq box29675_6_gram12_checked box29675_6_gram13_checked

def box29675_6_gram9 : Tree 12 := .split 7 0xa940b485b185b891548192819081 0 8 (92600923087172) box29675_6_gram10 box29675_6_gram11
private theorem box29675_6_gram9_checked : box29675_6_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram9_run box29675_6_gram9_left_eq box29675_6_gram9_right_eq box29675_6_gram10_checked box29675_6_gram11_checked

private def box29675_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481))).map Grid.toRows)
private def box29675_6_gram16_run0 : Option (Grid 12) := box29675_6_gram16_run0Rows.map Grid.ofRows
private theorem box29675_6_gram16_run0_eq : (box29675_6_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481)) = box29675_6_gram16_run0 := by decide +kernel

private theorem box29675_6_gram16_run : box29675_6_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481) = box29675_6_gram16_run0 :=
  box29675_6_gram16_run0_eq

private def box29675_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram16_run0 0 0 0 8 (92600923087172) false).map Grid.toRows)
private def box29675_6_gram16_left : Option (Grid 12) := box29675_6_gram16_leftRows.map Grid.ofRows
private theorem box29675_6_gram16_left_eq : splitChild? row29675Orientation.signs box29675_6_gram16_run0 0 0 0 8 (92600923087172) false = box29675_6_gram16_left := by decide +kernel

private def box29675_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram16_run0 0 0 0 8 (92600923087172) true).map Grid.toRows)
private def box29675_6_gram16_right : Option (Grid 12) := box29675_6_gram16_rightRows.map Grid.ofRows
private theorem box29675_6_gram16_right_eq : splitChild? row29675Orientation.signs box29675_6_gram16_run0 0 0 0 8 (92600923087172) true = box29675_6_gram16_right := by decide +kernel

private def box29675_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram16_left.bind (run row29675Orientation.signs 32 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a4806480a54021308720832032106087a58690a4a89370828672647242814251502176802180a870a470a940874021306087a8746183908340813280874087208310))).map Grid.toRows)
private def box29675_6_gram17_run0 : Option (Grid 12) := box29675_6_gram17_run0Rows.map Grid.ofRows
private theorem box29675_6_gram17_run0_eq : (box29675_6_gram16_left.bind (run row29675Orientation.signs 32 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a4806480a54021308720832032106087a58690a4a89370828672647242814251502176802180a870a470a940874021306087a8746183908340813280874087208310)) = box29675_6_gram17_run0 := by decide +kernel

private def box29675_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram17_run0.bind (run row29675Orientation.signs 32 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a480))).map Grid.toRows)
private def box29675_6_gram17_run32 : Option (Grid 12) := box29675_6_gram17_run32Rows.map Grid.ofRows
private theorem box29675_6_gram17_run32_eq : (box29675_6_gram17_run0.bind (run row29675Orientation.signs 32 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a480)) = box29675_6_gram17_run32 := by decide +kernel

private def box29675_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram17_run32.bind (run row29675Orientation.signs 24 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481))).map Grid.toRows)
private def box29675_6_gram17_run64 : Option (Grid 12) := box29675_6_gram17_run64Rows.map Grid.ofRows
private theorem box29675_6_gram17_run64_eq : (box29675_6_gram17_run32.bind (run row29675Orientation.signs 24 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481)) = box29675_6_gram17_run64 := by decide +kernel

private theorem box29675_6_gram17_run : box29675_6_gram16_left.bind (run row29675Orientation.signs 88 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a4806480a54021308720832032106087a58690a4a89370828672647242814251502176802180a870a470a940874021306087a8746183908340813280874087208310) = box29675_6_gram17_run64 :=
  run_from_eq row29675Orientation.signs 32 56 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a4806480a54021308720832032106087a58690a4a89370828672647242814251502176802180a870a470a940874021306087a8746183908340813280874087208310 box29675_6_gram17_run0_eq (run_from_eq row29675Orientation.signs 32 24 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a480 box29675_6_gram17_run32_eq (box29675_6_gram17_run64_eq))

def box29675_6_gram17 : Tree 12 := .close 88 0x70b5b075b094b06290a1b7815081b86175a0a18050a8a5b6b7a6a186ba85b485b18565846184a893a06365b271626481b861b261a570ba4083206310321064a7a5b6658461848672b0626532a4806180ba40a84021307620321064a7b09475847184a89386726072b06250217680a4806480a54021308720832032106087a58690a4a89370828672647242814251502176802180a870a470a940874021306087a8746183908340813280874087208310
private theorem box29675_6_gram17_checked : box29675_6_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram17_run (by decide +kernel)

private def box29675_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram16_right.bind (run row29675Orientation.signs 2 0xa8748740))).map Grid.toRows)
private def box29675_6_gram18_run0 : Option (Grid 12) := box29675_6_gram18_run0Rows.map Grid.ofRows
private theorem box29675_6_gram18_run0_eq : (box29675_6_gram16_right.bind (run row29675Orientation.signs 2 0xa8748740)) = box29675_6_gram18_run0 := by decide +kernel

private theorem box29675_6_gram18_run : box29675_6_gram16_right.bind (run row29675Orientation.signs 2 0xa8748740) = box29675_6_gram18_run0 :=
  box29675_6_gram18_run0_eq

private def box29675_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram18_run0 0 0 1 8 (-78285928836312) false).map Grid.toRows)
private def box29675_6_gram18_left : Option (Grid 12) := box29675_6_gram18_leftRows.map Grid.ofRows
private theorem box29675_6_gram18_left_eq : splitChild? row29675Orientation.signs box29675_6_gram18_run0 0 0 1 8 (-78285928836312) false = box29675_6_gram18_left := by decide +kernel

private def box29675_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram18_run0 0 0 1 8 (-78285928836312) true).map Grid.toRows)
private def box29675_6_gram18_right : Option (Grid 12) := box29675_6_gram18_rightRows.map Grid.ofRows
private theorem box29675_6_gram18_right_eq : splitChild? row29675Orientation.signs box29675_6_gram18_run0 0 0 1 8 (-78285928836312) true = box29675_6_gram18_right := by decide +kernel

private def box29675_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram18_left.bind (run row29675Orientation.signs 7 0xa940b485b1856182b89154819081))).map Grid.toRows)
private def box29675_6_gram19_run0 : Option (Grid 12) := box29675_6_gram19_run0Rows.map Grid.ofRows
private theorem box29675_6_gram19_run0_eq : (box29675_6_gram18_left.bind (run row29675Orientation.signs 7 0xa940b485b1856182b89154819081)) = box29675_6_gram19_run0 := by decide +kernel

private theorem box29675_6_gram19_run : box29675_6_gram18_left.bind (run row29675Orientation.signs 7 0xa940b485b1856182b89154819081) = box29675_6_gram19_run0 :=
  box29675_6_gram19_run0_eq

private def box29675_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram19_run0 0 0 0 8 (103947605721222) false).map Grid.toRows)
private def box29675_6_gram19_left : Option (Grid 12) := box29675_6_gram19_leftRows.map Grid.ofRows
private theorem box29675_6_gram19_left_eq : splitChild? row29675Orientation.signs box29675_6_gram19_run0 0 0 0 8 (103947605721222) false = box29675_6_gram19_left := by decide +kernel

private def box29675_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram19_run0 0 0 0 8 (103947605721222) true).map Grid.toRows)
private def box29675_6_gram19_right : Option (Grid 12) := box29675_6_gram19_rightRows.map Grid.ofRows
private theorem box29675_6_gram19_right_eq : splitChild? row29675Orientation.signs box29675_6_gram19_run0 0 0 0 8 (103947605721222) true = box29675_6_gram19_right := by decide +kernel

private def box29675_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram19_left.bind (run row29675Orientation.signs 32 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a0837082657264726132528142815081a9807680a4802180a870a470ba40874021306187b094758471845084a8939083425370824381408163803280874087208310))).map Grid.toRows)
private def box29675_6_gram20_run0 : Option (Grid 12) := box29675_6_gram20_run0Rows.map Grid.ofRows
private theorem box29675_6_gram20_run0_eq : (box29675_6_gram19_left.bind (run row29675Orientation.signs 32 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a0837082657264726132528142815081a9807680a4802180a870a470ba40874021306187b094758471845084a8939083425370824381408163803280874087208310)) = box29675_6_gram20_run0 := by decide +kernel

private def box29675_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram20_run0.bind (run row29675Orientation.signs 27 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a083))).map Grid.toRows)
private def box29675_6_gram20_run32 : Option (Grid 12) := box29675_6_gram20_run32Rows.map Grid.ofRows
private theorem box29675_6_gram20_run32_eq : (box29675_6_gram20_run0.bind (run row29675Orientation.signs 27 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a083)) = box29675_6_gram20_run32 := by decide +kernel

private theorem box29675_6_gram20_run : box29675_6_gram19_left.bind (run row29675Orientation.signs 59 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a0837082657264726132528142815081a9807680a4802180a870a470ba40874021306187b094758471845084a8939083425370824381408163803280874087208310) = box29675_6_gram20_run32 :=
  run_from_eq row29675Orientation.signs 32 27 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a0837082657264726132528142815081a9807680a4802180a870a470ba40874021306187b094758471845084a8939083425370824381408163803280874087208310 box29675_6_gram20_run0_eq (box29675_6_gram20_run32_eq)

def box29675_6_gram20 : Tree 12 := .close 59 0xb075b0a4b0947584a093b463b4a2ba52b781b26187a06480a280a4704350ba40a840a540b3a963a864a7a5b6b7a690a46184a893a0837082657264726132528142815081a9807680a4802180a870a470ba40874021306187b094758471845084a8939083425370824381408163803280874087208310
private theorem box29675_6_gram20_checked : box29675_6_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram20_run (by decide +kernel)

private def box29675_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram19_right.bind (run row29675Orientation.signs 4 0x4350908150818740))).map Grid.toRows)
private def box29675_6_gram21_run0 : Option (Grid 12) := box29675_6_gram21_run0Rows.map Grid.ofRows
private theorem box29675_6_gram21_run0_eq : (box29675_6_gram19_right.bind (run row29675Orientation.signs 4 0x4350908150818740)) = box29675_6_gram21_run0 := by decide +kernel

private theorem box29675_6_gram21_run : box29675_6_gram19_right.bind (run row29675Orientation.signs 4 0x4350908150818740) = box29675_6_gram21_run0 :=
  box29675_6_gram21_run0_eq

private def box29675_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram21_run0 0 0 1 8 (-84108110911345) false).map Grid.toRows)
private def box29675_6_gram21_left : Option (Grid 12) := box29675_6_gram21_leftRows.map Grid.ofRows
private theorem box29675_6_gram21_left_eq : splitChild? row29675Orientation.signs box29675_6_gram21_run0 0 0 1 8 (-84108110911345) false = box29675_6_gram21_left := by decide +kernel

private def box29675_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram21_run0 0 0 1 8 (-84108110911345) true).map Grid.toRows)
private def box29675_6_gram21_right : Option (Grid 12) := box29675_6_gram21_rightRows.map Grid.ofRows
private theorem box29675_6_gram21_right_eq : splitChild? row29675Orientation.signs box29675_6_gram21_run0 0 0 1 8 (-84108110911345) true = box29675_6_gram21_right := by decide +kernel

private def box29675_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram21_left.bind (run row29675Orientation.signs 32 0x52b6b2a5a275a25375a0ba4065a7a5b6657275a0a5b6657275a07680a5407540a5b6708265727680a470ba4087404031b485b09475846532548143819081508132808310))).map Grid.toRows)
private def box29675_6_gram22_run0 : Option (Grid 12) := box29675_6_gram22_run0Rows.map Grid.ofRows
private theorem box29675_6_gram22_run0_eq : (box29675_6_gram21_left.bind (run row29675Orientation.signs 32 0x52b6b2a5a275a25375a0ba4065a7a5b6657275a0a5b6657275a07680a5407540a5b6708265727680a470ba4087404031b485b09475846532548143819081508132808310)) = box29675_6_gram22_run0 := by decide +kernel

private def box29675_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram22_run0.bind (run row29675Orientation.signs 2 0x52b6b2a5))).map Grid.toRows)
private def box29675_6_gram22_run32 : Option (Grid 12) := box29675_6_gram22_run32Rows.map Grid.ofRows
private theorem box29675_6_gram22_run32_eq : (box29675_6_gram22_run0.bind (run row29675Orientation.signs 2 0x52b6b2a5)) = box29675_6_gram22_run32 := by decide +kernel

private theorem box29675_6_gram22_run : box29675_6_gram21_left.bind (run row29675Orientation.signs 34 0x52b6b2a5a275a25375a0ba4065a7a5b6657275a0a5b6657275a07680a5407540a5b6708265727680a470ba4087404031b485b09475846532548143819081508132808310) = box29675_6_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x52b6b2a5a275a25375a0ba4065a7a5b6657275a0a5b6657275a07680a5407540a5b6708265727680a470ba4087404031b485b09475846532548143819081508132808310 box29675_6_gram22_run0_eq (box29675_6_gram22_run32_eq)

def box29675_6_gram22 : Tree 12 := .close 34 0x52b6b2a5a275a25375a0ba4065a7a5b6657275a0a5b6657275a07680a5407540a5b6708265727680a470ba4087404031b485b09475846532548143819081508132808310
private theorem box29675_6_gram22_checked : box29675_6_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram22_run (by decide +kernel)

private def box29675_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram21_right.bind (run row29675Orientation.signs 32 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6b7a675847184218497a3a09370826572735287a0a98076804280a870ba408740b0947584a893408153414031a940908342536532958154814381508132808310))).map Grid.toRows)
private def box29675_6_gram23_run0 : Option (Grid 12) := box29675_6_gram23_run0Rows.map Grid.ofRows
private theorem box29675_6_gram23_run0_eq : (box29675_6_gram21_right.bind (run row29675Orientation.signs 32 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6b7a675847184218497a3a09370826572735287a0a98076804280a870ba408740b0947584a893408153414031a940908342536532958154814381508132808310)) = box29675_6_gram23_run0 := by decide +kernel

private def box29675_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram23_run0.bind (run row29675Orientation.signs 13 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6))).map Grid.toRows)
private def box29675_6_gram23_run32 : Option (Grid 12) := box29675_6_gram23_run32Rows.map Grid.ofRows
private theorem box29675_6_gram23_run32_eq : (box29675_6_gram23_run0.bind (run row29675Orientation.signs 13 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6)) = box29675_6_gram23_run32 := by decide +kernel

private theorem box29675_6_gram23_run : box29675_6_gram21_right.bind (run row29675Orientation.signs 45 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6b7a675847184218497a3a09370826572735287a0a98076804280a870ba408740b0947584a893408153414031a940908342536532958154814381508132808310) = box29675_6_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6b7a675847184218497a3a09370826572735287a0a98076804280a870ba408740b0947584a893408153414031a940908342536532958154814381508132808310 box29675_6_gram23_run0_eq (box29675_6_gram23_run32_eq)

def box29675_6_gram23 : Tree 12 := .close 45 0x97b5758497a37352b78197815281b87187a075a02180a540a5b6b7a675847184218497a3a09370826572735287a0a98076804280a870ba408740b0947584a893408153414031a940908342536532958154814381508132808310
private theorem box29675_6_gram23_checked : box29675_6_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram23_run (by decide +kernel)

def box29675_6_gram21 : Tree 12 := .split 4 0x4350908150818740 1 8 (-84108110911345) box29675_6_gram22 box29675_6_gram23
private theorem box29675_6_gram21_checked : box29675_6_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram21_run box29675_6_gram21_left_eq box29675_6_gram21_right_eq box29675_6_gram22_checked box29675_6_gram23_checked

def box29675_6_gram19 : Tree 12 := .split 7 0xa940b485b1856182b89154819081 0 8 (103947605721222) box29675_6_gram20 box29675_6_gram21
private theorem box29675_6_gram19_checked : box29675_6_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram19_run box29675_6_gram19_left_eq box29675_6_gram19_right_eq box29675_6_gram20_checked box29675_6_gram21_checked

private def box29675_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram18_right.bind (run row29675Orientation.signs 11 0xa58690a4a893a870a470a9408740b485548140818310))).map Grid.toRows)
private def box29675_6_gram24_run0 : Option (Grid 12) := box29675_6_gram24_run0Rows.map Grid.ofRows
private theorem box29675_6_gram24_run0_eq : (box29675_6_gram18_right.bind (run row29675Orientation.signs 11 0xa58690a4a893a870a470a9408740b485548140818310)) = box29675_6_gram24_run0 := by decide +kernel

private theorem box29675_6_gram24_run : box29675_6_gram18_right.bind (run row29675Orientation.signs 11 0xa58690a4a893a870a470a9408740b485548140818310) = box29675_6_gram24_run0 :=
  box29675_6_gram24_run0_eq

private def box29675_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram24_run0 0 0 0 8 (103947605721222) false).map Grid.toRows)
private def box29675_6_gram24_left : Option (Grid 12) := box29675_6_gram24_leftRows.map Grid.ofRows
private theorem box29675_6_gram24_left_eq : splitChild? row29675Orientation.signs box29675_6_gram24_run0 0 0 0 8 (103947605721222) false = box29675_6_gram24_left := by decide +kernel

private def box29675_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram24_run0 0 0 0 8 (103947605721222) true).map Grid.toRows)
private def box29675_6_gram24_right : Option (Grid 12) := box29675_6_gram24_rightRows.map Grid.ofRows
private theorem box29675_6_gram24_right_eq : splitChild? row29675Orientation.signs box29675_6_gram24_run0 0 0 0 8 (103947605721222) true = box29675_6_gram24_right := by decide +kernel

private def box29675_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram24_left.bind (run row29675Orientation.signs 10 0x80a7a094a893908370824081a840874087208310))).map Grid.toRows)
private def box29675_6_gram25_run0 : Option (Grid 12) := box29675_6_gram25_run0Rows.map Grid.ofRows
private theorem box29675_6_gram25_run0_eq : (box29675_6_gram24_left.bind (run row29675Orientation.signs 10 0x80a7a094a893908370824081a840874087208310)) = box29675_6_gram25_run0 := by decide +kernel

private theorem box29675_6_gram25_run : box29675_6_gram24_left.bind (run row29675Orientation.signs 10 0x80a7a094a893908370824081a840874087208310) = box29675_6_gram25_run0 :=
  box29675_6_gram25_run0_eq

def box29675_6_gram25 : Tree 12 := .close 10 0x80a7a094a893908370824081a840874087208310
private theorem box29675_6_gram25_checked : box29675_6_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram25_run (by decide +kernel)

private def box29675_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram24_right.bind (run row29675Orientation.signs 32 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a864a7a5b6b7a690a47184a0937082657287a0a9807680a480a470ba40a8408740a540608790a4b0947584a89365839083438150814081a9807680638087408310))).map Grid.toRows)
private def box29675_6_gram26_run0 : Option (Grid 12) := box29675_6_gram26_run0Rows.map Grid.ofRows
private theorem box29675_6_gram26_run0_eq : (box29675_6_gram24_right.bind (run row29675Orientation.signs 32 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a864a7a5b6b7a690a47184a0937082657287a0a9807680a480a470ba40a8408740a540608790a4b0947584a89365839083438150814081a9807680638087408310)) = box29675_6_gram26_run0 := by decide +kernel

private def box29675_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram26_run0.bind (run row29675Orientation.signs 14 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a8))).map Grid.toRows)
private def box29675_6_gram26_run32 : Option (Grid 12) := box29675_6_gram26_run32Rows.map Grid.ofRows
private theorem box29675_6_gram26_run32_eq : (box29675_6_gram26_run0.bind (run row29675Orientation.signs 14 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a8)) = box29675_6_gram26_run32 := by decide +kernel

private theorem box29675_6_gram26_run : box29675_6_gram24_right.bind (run row29675Orientation.signs 46 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a864a7a5b6b7a690a47184a0937082657287a0a9807680a480a470ba40a8408740a540608790a4b0947584a89365839083438150814081a9807680638087408310) = box29675_6_gram26_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a864a7a5b6b7a690a47184a0937082657287a0a9807680a480a470ba40a8408740a540608790a4b0947584a89365839083438150814081a9807680638087408310 box29675_6_gram26_run0_eq (box29675_6_gram26_run32_eq)

def box29675_6_gram26 : Tree 12 := .close 46 0xb075b0947584b4637082b781508187a064804350b3a964a863a850a864a7a5b6b7a690a47184a0937082657287a0a9807680a480a470ba40a8408740a540608790a4b0947584a89365839083438150814081a9807680638087408310
private theorem box29675_6_gram26_checked : box29675_6_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram26_run (by decide +kernel)

def box29675_6_gram24 : Tree 12 := .split 11 0xa58690a4a893a870a470a9408740b485548140818310 0 8 (103947605721222) box29675_6_gram25 box29675_6_gram26
private theorem box29675_6_gram24_checked : box29675_6_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram24_run box29675_6_gram24_left_eq box29675_6_gram24_right_eq box29675_6_gram25_checked box29675_6_gram26_checked

def box29675_6_gram18 : Tree 12 := .split 2 0xa8748740 1 8 (-78285928836312) box29675_6_gram19 box29675_6_gram24
private theorem box29675_6_gram18_checked : box29675_6_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram18_run box29675_6_gram18_left_eq box29675_6_gram18_right_eq box29675_6_gram19_checked box29675_6_gram24_checked

def box29675_6_gram16 : Tree 12 := .split 3 0x9541b4855481 0 8 (92600923087172) box29675_6_gram17 box29675_6_gram18
private theorem box29675_6_gram16_checked : box29675_6_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram16_run box29675_6_gram16_left_eq box29675_6_gram16_right_eq box29675_6_gram17_checked box29675_6_gram18_checked

def box29675_6_gram8 : Tree 12 := .split 0 0x0 1 8 (-89930292986378) box29675_6_gram9 box29675_6_gram16
private theorem box29675_6_gram8_checked : box29675_6_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram8_run box29675_6_gram8_left_eq box29675_6_gram8_right_eq box29675_6_gram9_checked box29675_6_gram16_checked

def box29675_6_gram6 : Tree 12 := .split 2 0xb185b891 0 8 (69907557819072) box29675_6_gram7 box29675_6_gram8
private theorem box29675_6_gram6_checked : box29675_6_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram6_run box29675_6_gram6_left_eq box29675_6_gram6_right_eq box29675_6_gram7_checked box29675_6_gram8_checked

private def box29675_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram5_right.bind (run row29675Orientation.signs 11 0x71848154548187208154548181545481954181545481))).map Grid.toRows)
private def box29675_6_gram27_run0 : Option (Grid 12) := box29675_6_gram27_run0Rows.map Grid.ofRows
private theorem box29675_6_gram27_run0_eq : (box29675_6_gram5_right.bind (run row29675Orientation.signs 11 0x71848154548187208154548181545481954181545481)) = box29675_6_gram27_run0 := by decide +kernel

private theorem box29675_6_gram27_run : box29675_6_gram5_right.bind (run row29675Orientation.signs 11 0x71848154548187208154548181545481954181545481) = box29675_6_gram27_run0 :=
  box29675_6_gram27_run0_eq

private def box29675_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram27_run0 0 0 0 8 (71272266447722) false).map Grid.toRows)
private def box29675_6_gram27_left : Option (Grid 12) := box29675_6_gram27_leftRows.map Grid.ofRows
private theorem box29675_6_gram27_left_eq : splitChild? row29675Orientation.signs box29675_6_gram27_run0 0 0 0 8 (71272266447722) false = box29675_6_gram27_left := by decide +kernel

private def box29675_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram27_run0 0 0 0 8 (71272266447722) true).map Grid.toRows)
private def box29675_6_gram27_right : Option (Grid 12) := box29675_6_gram27_rightRows.map Grid.ofRows
private theorem box29675_6_gram27_right_eq : splitChild? row29675Orientation.signs box29675_6_gram27_run0 0 0 0 8 (71272266447722) true = box29675_6_gram27_right := by decide +kernel

private def box29675_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram27_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_6_gram28_run0 : Option (Grid 12) := box29675_6_gram28_run0Rows.map Grid.ofRows
private theorem box29675_6_gram28_run0_eq : (box29675_6_gram27_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_6_gram28_run0 := by decide +kernel

private theorem box29675_6_gram28_run : box29675_6_gram27_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_6_gram28_run0 :=
  box29675_6_gram28_run0_eq

def box29675_6_gram28 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_6_gram28_checked : box29675_6_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram28_run (by decide +kernel)

private def box29675_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram27_right.bind (run row29675Orientation.signs 32 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081a470ba408740b485b0947584815494815481408187217680a280a8408740b895b48590a47184a8748154b8919581948154814081a47087408154548150814081))).map Grid.toRows)
private def box29675_6_gram29_run0 : Option (Grid 12) := box29675_6_gram29_run0Rows.map Grid.ofRows
private theorem box29675_6_gram29_run0_eq : (box29675_6_gram27_right.bind (run row29675Orientation.signs 32 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081a470ba408740b485b0947584815494815481408187217680a280a8408740b895b48590a47184a8748154b8919581948154814081a47087408154548150814081)) = box29675_6_gram29_run0 := by decide +kernel

private def box29675_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram29_run0.bind (run row29675Orientation.signs 31 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081))).map Grid.toRows)
private def box29675_6_gram29_run32 : Option (Grid 12) := box29675_6_gram29_run32Rows.map Grid.ofRows
private theorem box29675_6_gram29_run32_eq : (box29675_6_gram29_run0.bind (run row29675Orientation.signs 31 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081)) = box29675_6_gram29_run32 := by decide +kernel

private theorem box29675_6_gram29_run : box29675_6_gram27_right.bind (run row29675Orientation.signs 63 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081a470ba408740b485b0947584815494815481408187217680a280a8408740b895b48590a47184a8748154b8919581948154814081a47087408154548150814081) = box29675_6_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 31 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081a470ba408740b485b0947584815494815481408187217680a280a8408740b895b48590a47184a8748154b8919581948154814081a47087408154548150814081 box29675_6_gram29_run0_eq (box29675_6_gram29_run32_eq)

private def box29675_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram29_run32 0 0 0 8 (93283277401497) false).map Grid.toRows)
private def box29675_6_gram29_left : Option (Grid 12) := box29675_6_gram29_leftRows.map Grid.ofRows
private theorem box29675_6_gram29_left_eq : splitChild? row29675Orientation.signs box29675_6_gram29_run32 0 0 0 8 (93283277401497) false = box29675_6_gram29_left := by decide +kernel

private def box29675_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram29_run32 0 0 0 8 (93283277401497) true).map Grid.toRows)
private def box29675_6_gram29_right : Option (Grid 12) := box29675_6_gram29_rightRows.map Grid.ofRows
private theorem box29675_6_gram29_right_eq : splitChild? row29675Orientation.signs box29675_6_gram29_run32 0 0 0 8 (93283277401497) true = box29675_6_gram29_right := by decide +kernel

private def box29675_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram29_left.bind (run row29675Orientation.signs 2 0x80938310))).map Grid.toRows)
private def box29675_6_gram30_run0 : Option (Grid 12) := box29675_6_gram30_run0Rows.map Grid.ofRows
private theorem box29675_6_gram30_run0_eq : (box29675_6_gram29_left.bind (run row29675Orientation.signs 2 0x80938310)) = box29675_6_gram30_run0 := by decide +kernel

private theorem box29675_6_gram30_run : box29675_6_gram29_left.bind (run row29675Orientation.signs 2 0x80938310) = box29675_6_gram30_run0 :=
  box29675_6_gram30_run0_eq

def box29675_6_gram30 : Tree 12 := .close 2 0x80938310
private theorem box29675_6_gram30_checked : box29675_6_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram30_run (by decide +kernel)

private def box29675_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram29_right.bind (run row29675Orientation.signs 17 0xb0544051b470b750b4507540b7a670b5b0947584908376a2b7815081408187408310))).map Grid.toRows)
private def box29675_6_gram31_run0 : Option (Grid 12) := box29675_6_gram31_run0Rows.map Grid.ofRows
private theorem box29675_6_gram31_run0_eq : (box29675_6_gram29_right.bind (run row29675Orientation.signs 17 0xb0544051b470b750b4507540b7a670b5b0947584908376a2b7815081408187408310)) = box29675_6_gram31_run0 := by decide +kernel

private theorem box29675_6_gram31_run : box29675_6_gram29_right.bind (run row29675Orientation.signs 17 0xb0544051b470b750b4507540b7a670b5b0947584908376a2b7815081408187408310) = box29675_6_gram31_run0 :=
  box29675_6_gram31_run0_eq

def box29675_6_gram31 : Tree 12 := .close 17 0xb0544051b470b750b4507540b7a670b5b0947584908376a2b7815081408187408310
private theorem box29675_6_gram31_checked : box29675_6_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram31_run (by decide +kernel)

def box29675_6_gram29 : Tree 12 := .split 63 0xb7a6a27576a2ba40a5b6b485b185a27590a47584948140818721a470ba40a9408740a540a5b6b895b485b09471845084815470826572b891958154814081a470ba408740b485b0947584815494815481408187217680a280a8408740b895b48590a47184a8748154b8919581948154814081a47087408154548150814081 0 8 (93283277401497) box29675_6_gram30 box29675_6_gram31
private theorem box29675_6_gram29_checked : box29675_6_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram29_run box29675_6_gram29_left_eq box29675_6_gram29_right_eq box29675_6_gram30_checked box29675_6_gram31_checked

def box29675_6_gram27 : Tree 12 := .split 11 0x71848154548187208154548181545481954181545481 0 8 (71272266447722) box29675_6_gram28 box29675_6_gram29
private theorem box29675_6_gram27_checked : box29675_6_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box29675_6_gram27_run box29675_6_gram27_left_eq box29675_6_gram27_right_eq box29675_6_gram28_checked box29675_6_gram29_checked

def box29675_6_gram5 : Tree 12 := .split 1 0x6082 1 8 (-66641564686245) box29675_6_gram6 box29675_6_gram27
theorem box29675_6_gram5_checked : box29675_6_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram5_run box29675_6_gram5_left_eq box29675_6_gram5_right_eq box29675_6_gram6_checked box29675_6_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
