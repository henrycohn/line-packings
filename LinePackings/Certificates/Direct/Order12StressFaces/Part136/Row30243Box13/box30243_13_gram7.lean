module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.Bounds

/-! # Gram checks for row 30243 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_13_gram7_run : box30243_13_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_13_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_13_gram1_right

private def box30243_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram1_right 0 0 1 3 (83724758137813) false).map Grid.toRows)
private def box30243_13_gram7_left : Option (Grid 12) := box30243_13_gram7_leftRows.map Grid.ofRows
private theorem box30243_13_gram7_left_eq : splitChild? row30243Orientation.signs box30243_13_gram1_right 0 0 1 3 (83724758137813) false = box30243_13_gram7_left := by decide +kernel

private def box30243_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram1_right 0 0 1 3 (83724758137813) true).map Grid.toRows)
private def box30243_13_gram7_right : Option (Grid 12) := box30243_13_gram7_rightRows.map Grid.ofRows
private theorem box30243_13_gram7_right_eq : splitChild? row30243Orientation.signs box30243_13_gram1_right 0 0 1 3 (83724758137813) true = box30243_13_gram7_right := by decide +kernel

private def box30243_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram7_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_13_gram8_run0 : Option (Grid 12) := box30243_13_gram8_run0Rows.map Grid.ofRows
private theorem box30243_13_gram8_run0_eq : (box30243_13_gram7_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_13_gram8_run0 := by decide +kernel

private theorem box30243_13_gram8_run : box30243_13_gram7_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_13_gram8_run0 :=
  box30243_13_gram8_run0_eq

private def box30243_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram8_run0 0 0 3 4 (36569077282185) false).map Grid.toRows)
private def box30243_13_gram8_left : Option (Grid 12) := box30243_13_gram8_leftRows.map Grid.ofRows
private theorem box30243_13_gram8_left_eq : splitChild? row30243Orientation.signs box30243_13_gram8_run0 0 0 3 4 (36569077282185) false = box30243_13_gram8_left := by decide +kernel

private def box30243_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram8_run0 0 0 3 4 (36569077282185) true).map Grid.toRows)
private def box30243_13_gram8_right : Option (Grid 12) := box30243_13_gram8_rightRows.map Grid.ofRows
private theorem box30243_13_gram8_right_eq : splitChild? row30243Orientation.signs box30243_13_gram8_run0 0 0 3 4 (36569077282185) true = box30243_13_gram8_right := by decide +kernel

private def box30243_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram8_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_13_gram9_run0 : Option (Grid 12) := box30243_13_gram9_run0Rows.map Grid.ofRows
private theorem box30243_13_gram9_run0_eq : (box30243_13_gram8_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_13_gram9_run0 := by decide +kernel

private theorem box30243_13_gram9_run : box30243_13_gram8_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_13_gram9_run0 :=
  box30243_13_gram9_run0_eq

private def box30243_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram9_run0 0 0 1 3 (55703525120070) false).map Grid.toRows)
private def box30243_13_gram9_left : Option (Grid 12) := box30243_13_gram9_leftRows.map Grid.ofRows
private theorem box30243_13_gram9_left_eq : splitChild? row30243Orientation.signs box30243_13_gram9_run0 0 0 1 3 (55703525120070) false = box30243_13_gram9_left := by decide +kernel

private def box30243_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram9_run0 0 0 1 3 (55703525120070) true).map Grid.toRows)
private def box30243_13_gram9_right : Option (Grid 12) := box30243_13_gram9_rightRows.map Grid.ofRows
private theorem box30243_13_gram9_right_eq : splitChild? row30243Orientation.signs box30243_13_gram9_run0 0 0 1 3 (55703525120070) true = box30243_13_gram9_right := by decide +kernel

private def box30243_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram9_left.bind (run row30243Orientation.signs 6 0x217081759184845371535431))).map Grid.toRows)
private def box30243_13_gram10_run0 : Option (Grid 12) := box30243_13_gram10_run0Rows.map Grid.ofRows
private theorem box30243_13_gram10_run0_eq : (box30243_13_gram9_left.bind (run row30243Orientation.signs 6 0x217081759184845371535431)) = box30243_13_gram10_run0 := by decide +kernel

private theorem box30243_13_gram10_run : box30243_13_gram9_left.bind (run row30243Orientation.signs 6 0x217081759184845371535431) = box30243_13_gram10_run0 :=
  box30243_13_gram10_run0_eq

private def box30243_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram10_run0 0 0 3 4 (19329986426846) false).map Grid.toRows)
private def box30243_13_gram10_left : Option (Grid 12) := box30243_13_gram10_leftRows.map Grid.ofRows
private theorem box30243_13_gram10_left_eq : splitChild? row30243Orientation.signs box30243_13_gram10_run0 0 0 3 4 (19329986426846) false = box30243_13_gram10_left := by decide +kernel

private def box30243_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram10_run0 0 0 3 4 (19329986426846) true).map Grid.toRows)
private def box30243_13_gram10_right : Option (Grid 12) := box30243_13_gram10_rightRows.map Grid.ofRows
private theorem box30243_13_gram10_right_eq : splitChild? row30243Orientation.signs box30243_13_gram10_run0 0 0 3 4 (19329986426846) true = box30243_13_gram10_right := by decide +kernel

private def box30243_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram10_left.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa186826565439143a681938186316431612064a88643914361436043a6819381643164a8863164ba61a8a6816120b497b394a574a174a154845374536053504354314031))).map Grid.toRows)
private def box30243_13_gram11_run0 : Option (Grid 12) := box30243_13_gram11_run0Rows.map Grid.ofRows
private theorem box30243_13_gram11_run0_eq : (box30243_13_gram10_left.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa186826565439143a681938186316431612064a88643914361436043a6819381643164a8863164ba61a8a6816120b497b394a574a174a154845374536053504354314031)) = box30243_13_gram11_run0 := by decide +kernel

private def box30243_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_run0.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa1868265))).map Grid.toRows)
private def box30243_13_gram11_run32 : Option (Grid 12) := box30243_13_gram11_run32Rows.map Grid.ofRows
private theorem box30243_13_gram11_run32_eq : (box30243_13_gram11_run0.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa1868265)) = box30243_13_gram11_run32 := by decide +kernel

private def box30243_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_run32.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a28186316531))).map Grid.toRows)
private def box30243_13_gram11_run64 : Option (Grid 12) := box30243_13_gram11_run64Rows.map Grid.ofRows
private theorem box30243_13_gram11_run64_eq : (box30243_13_gram11_run32.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a28186316531)) = box30243_13_gram11_run64 := by decide +kernel

private def box30243_13_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_run64.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a681938186316531))).map Grid.toRows)
private def box30243_13_gram11_run96 : Option (Grid 12) := box30243_13_gram11_run96Rows.map Grid.ofRows
private theorem box30243_13_gram11_run96_eq : (box30243_13_gram11_run64.bind (run row30243Orientation.signs 32 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a681938186316531)) = box30243_13_gram11_run96 := by decide +kernel

private def box30243_13_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_run96.bind (run row30243Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box30243_13_gram11_run128 : Option (Grid 12) := box30243_13_gram11_run128Rows.map Grid.ofRows
private theorem box30243_13_gram11_run128_eq : (box30243_13_gram11_run96.bind (run row30243Orientation.signs 1 0x64ba)) = box30243_13_gram11_run128 := by decide +kernel

private theorem box30243_13_gram11_run : box30243_13_gram10_left.bind (run row30243Orientation.signs 129 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa186826565439143a681938186316431612064a88643914361436043a6819381643164a8863164ba61a8a6816120b497b394a574a174a154845374536053504354314031) = box30243_13_gram11_run128 :=
  run_from_eq row30243Orientation.signs 32 97 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa186826565439143a681938186316431612064a88643914361436043a6819381643164a8863164ba61a8a6816120b497b394a574a174a154845374536053504354314031 box30243_13_gram11_run0_eq (run_from_eq row30243Orientation.signs 32 65 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa1868265 box30243_13_gram11_run32_eq (run_from_eq row30243Orientation.signs 32 33 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a28186316531 box30243_13_gram11_run64_eq (run_from_eq row30243Orientation.signs 32 1 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a681938186316531 box30243_13_gram11_run96_eq (box30243_13_gram11_run128_eq))))

private def box30243_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram11_run128 0 0 1 3 (41692908611199) false).map Grid.toRows)
private def box30243_13_gram11_left : Option (Grid 12) := box30243_13_gram11_leftRows.map Grid.ofRows
private theorem box30243_13_gram11_left_eq : splitChild? row30243Orientation.signs box30243_13_gram11_run128 0 0 1 3 (41692908611199) false = box30243_13_gram11_left := by decide +kernel

private def box30243_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram11_run128 0 0 1 3 (41692908611199) true).map Grid.toRows)
private def box30243_13_gram11_right : Option (Grid 12) := box30243_13_gram11_rightRows.map Grid.ofRows
private theorem box30243_13_gram11_right_eq : splitChild? row30243Orientation.signs box30243_13_gram11_run128 0 0 1 3 (41692908611199) true = box30243_13_gram11_right := by decide +kernel

private def box30243_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_left.bind (run row30243Orientation.signs 32 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b07681758265a0548673a573b7537653745371534053b5436543914361436043b0625062615260526542a6819381b861b3614251a3415041863164315431803140314210))).map Grid.toRows)
private def box30243_13_gram12_run0 : Option (Grid 12) := box30243_13_gram12_run0Rows.map Grid.ofRows
private theorem box30243_13_gram12_run0_eq : (box30243_13_gram11_left.bind (run row30243Orientation.signs 32 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b07681758265a0548673a573b7537653745371534053b5436543914361436043b0625062615260526542a6819381b861b3614251a3415041863164315431803140314210)) = box30243_13_gram12_run0 := by decide +kernel

private def box30243_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram12_run0.bind (run row30243Orientation.signs 20 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b0768175))).map Grid.toRows)
private def box30243_13_gram12_run32 : Option (Grid 12) := box30243_13_gram12_run32Rows.map Grid.ofRows
private theorem box30243_13_gram12_run32_eq : (box30243_13_gram12_run0.bind (run row30243Orientation.signs 20 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b0768175)) = box30243_13_gram12_run32 := by decide +kernel

private theorem box30243_13_gram12_run : box30243_13_gram11_left.bind (run row30243Orientation.signs 52 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b07681758265a0548673a573b7537653745371534053b5436543914361436043b0625062615260526542a6819381b861b3614251a3415041863164315431803140314210) = box30243_13_gram12_run32 :=
  run_from_eq row30243Orientation.signs 32 20 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b07681758265a0548673a573b7537653745371534053b5436543914361436043b0625062615260526542a6819381b861b3614251a3415041863164315431803140314210 box30243_13_gram12_run0_eq (box30243_13_gram12_run32_eq)

def box30243_13_gram12 : Tree 12 := .close 52 0xb764b49376536453654365429381b361b1a06120421064bab19842a7a286a186a086b476b07681758265a0548673a573b7537653745371534053b5436543914361436043b0625062615260526542a6819381b861b3614251a3415041863164315431803140314210
private theorem box30243_13_gram12_checked : box30243_13_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram12_run (by decide +kernel)

private def box30243_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram11_right.bind (run row30243Orientation.signs 5 0x60525041603140316130))).map Grid.toRows)
private def box30243_13_gram13_run0 : Option (Grid 12) := box30243_13_gram13_run0Rows.map Grid.ofRows
private theorem box30243_13_gram13_run0_eq : (box30243_13_gram11_right.bind (run row30243Orientation.signs 5 0x60525041603140316130)) = box30243_13_gram13_run0 := by decide +kernel

private theorem box30243_13_gram13_run : box30243_13_gram11_right.bind (run row30243Orientation.signs 5 0x60525041603140316130) = box30243_13_gram13_run0 :=
  box30243_13_gram13_run0_eq

def box30243_13_gram13 : Tree 12 := .close 5 0x60525041603140316130
private theorem box30243_13_gram13_checked : box30243_13_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram13_run (by decide +kernel)

def box30243_13_gram11 : Tree 12 := .split 129 0x64baa2b6a186b1a4405365439143614360435043506261526052a68193816531215064baa1868673765340536543914360435043506261526052a68193818631653164bab286a186405376436543914361436043504350626152a681938186316531643164baa186b5a44053654391436143604350626152a6819381a2818631653164baa2b6a18665439143614360436152a68193818631653164baa1866543914361436152a6819381863164baa1866543914361436152a681938164baa186826565439143a681938186316431612064a88643914361436043a6819381643164a8863164ba61a8a6816120b497b394a574a174a154845374536053504354314031 1 3 (41692908611199) box30243_13_gram12 box30243_13_gram13
private theorem box30243_13_gram11_checked : box30243_13_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram11_run box30243_13_gram11_left_eq box30243_13_gram11_right_eq box30243_13_gram12_checked box30243_13_gram13_checked

private def box30243_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram10_right.bind (run row30243Orientation.signs 25 0x914393819143938191439381914393819143938191439381a35491439381a574a174a1547453605391435043938154314031))).map Grid.toRows)
private def box30243_13_gram14_run0 : Option (Grid 12) := box30243_13_gram14_run0Rows.map Grid.ofRows
private theorem box30243_13_gram14_run0_eq : (box30243_13_gram10_right.bind (run row30243Orientation.signs 25 0x914393819143938191439381914393819143938191439381a35491439381a574a174a1547453605391435043938154314031)) = box30243_13_gram14_run0 := by decide +kernel

private theorem box30243_13_gram14_run : box30243_13_gram10_right.bind (run row30243Orientation.signs 25 0x914393819143938191439381914393819143938191439381a35491439381a574a174a1547453605391435043938154314031) = box30243_13_gram14_run0 :=
  box30243_13_gram14_run0_eq

private def box30243_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram14_run0 0 0 1 3 (41692908611199) false).map Grid.toRows)
private def box30243_13_gram14_left : Option (Grid 12) := box30243_13_gram14_leftRows.map Grid.ofRows
private theorem box30243_13_gram14_left_eq : splitChild? row30243Orientation.signs box30243_13_gram14_run0 0 0 1 3 (41692908611199) false = box30243_13_gram14_left := by decide +kernel

private def box30243_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram14_run0 0 0 1 3 (41692908611199) true).map Grid.toRows)
private def box30243_13_gram14_right : Option (Grid 12) := box30243_13_gram14_rightRows.map Grid.ofRows
private theorem box30243_13_gram14_right_eq : splitChild? row30243Orientation.signs box30243_13_gram14_run0 0 0 1 3 (41692908611199) true = box30243_13_gram14_right := by decide +kernel

private def box30243_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram14_left.bind (run row30243Orientation.signs 32 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b961a8a9b6a35491436043a981a68196819381704196318631643164ba61a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130))).map Grid.toRows)
private def box30243_13_gram15_run0 : Option (Grid 12) := box30243_13_gram15_run0Rows.map Grid.ofRows
private theorem box30243_13_gram15_run0_eq : (box30243_13_gram14_left.bind (run row30243Orientation.signs 32 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b961a8a9b6a35491436043a981a68196819381704196318631643164ba61a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130)) = box30243_13_gram15_run0 := by decide +kernel

private def box30243_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram15_run0.bind (run row30243Orientation.signs 28 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b9))).map Grid.toRows)
private def box30243_13_gram15_run32 : Option (Grid 12) := box30243_13_gram15_run32Rows.map Grid.ofRows
private theorem box30243_13_gram15_run32_eq : (box30243_13_gram15_run0.bind (run row30243Orientation.signs 28 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b9)) = box30243_13_gram15_run32 := by decide +kernel

private theorem box30243_13_gram15_run : box30243_13_gram14_left.bind (run row30243Orientation.signs 60 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b961a8a9b6a35491436043a981a68196819381704196318631643164ba61a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130) = box30243_13_gram15_run32 :=
  run_from_eq row30243Orientation.signs 32 28 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b961a8a9b6a35491436043a981a68196819381704196318631643164ba61a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130 box30243_13_gram15_run0_eq (box30243_13_gram15_run32_eq)

def box30243_13_gram15 : Tree 12 := .close 60 0x9563954365436542938164314231612096ba64baa6b9b4a9a9b63254a9736543914360439781a68193819631863142702170612064baa6b961a8a9b6a35491436043a981a68196819381704196318631643164ba61a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130
private theorem box30243_13_gram15_checked : box30243_13_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram15_run (by decide +kernel)

private def box30243_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram14_right.bind (run row30243Orientation.signs 23 0xa8616130a6b961a8a9b6a1868175a174a67396738673765374537153a981768193816081a3416531543180316130))).map Grid.toRows)
private def box30243_13_gram16_run0 : Option (Grid 12) := box30243_13_gram16_run0Rows.map Grid.ofRows
private theorem box30243_13_gram16_run0_eq : (box30243_13_gram14_right.bind (run row30243Orientation.signs 23 0xa8616130a6b961a8a9b6a1868175a174a67396738673765374537153a981768193816081a3416531543180316130)) = box30243_13_gram16_run0 := by decide +kernel

private theorem box30243_13_gram16_run : box30243_13_gram14_right.bind (run row30243Orientation.signs 23 0xa8616130a6b961a8a9b6a1868175a174a67396738673765374537153a981768193816081a3416531543180316130) = box30243_13_gram16_run0 :=
  box30243_13_gram16_run0_eq

def box30243_13_gram16 : Tree 12 := .close 23 0xa8616130a6b961a8a9b6a1868175a174a67396738673765374537153a981768193816081a3416531543180316130
private theorem box30243_13_gram16_checked : box30243_13_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram16_run (by decide +kernel)

def box30243_13_gram14 : Tree 12 := .split 25 0x914393819143938191439381914393819143938191439381a35491439381a574a174a1547453605391435043938154314031 1 3 (41692908611199) box30243_13_gram15 box30243_13_gram16
private theorem box30243_13_gram14_checked : box30243_13_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram14_run box30243_13_gram14_left_eq box30243_13_gram14_right_eq box30243_13_gram15_checked box30243_13_gram16_checked

def box30243_13_gram10 : Tree 12 := .split 6 0x217081759184845371535431 3 4 (19329986426846) box30243_13_gram11 box30243_13_gram14
private theorem box30243_13_gram10_checked : box30243_13_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram10_run box30243_13_gram10_left_eq box30243_13_gram10_right_eq box30243_13_gram11_checked box30243_13_gram14_checked

private def box30243_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram9_right.bind (run row30243Orientation.signs 32 0xa574a564647354737453546174a0431064ba40a7a086a084a67386738073706376537681a381a0816051a341a0416531803150316130b497a1868175a1748653845374537153615360535043a6816531543140316130))).map Grid.toRows)
private def box30243_13_gram17_run0 : Option (Grid 12) := box30243_13_gram17_run0Rows.map Grid.ofRows
private theorem box30243_13_gram17_run0_eq : (box30243_13_gram9_right.bind (run row30243Orientation.signs 32 0xa574a564647354737453546174a0431064ba40a7a086a084a67386738073706376537681a381a0816051a341a0416531803150316130b497a1868175a1748653845374537153615360535043a6816531543140316130)) = box30243_13_gram17_run0 := by decide +kernel

private def box30243_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram17_run0.bind (run row30243Orientation.signs 11 0xa574a564647354737453546174a0431064ba40a7a086))).map Grid.toRows)
private def box30243_13_gram17_run32 : Option (Grid 12) := box30243_13_gram17_run32Rows.map Grid.ofRows
private theorem box30243_13_gram17_run32_eq : (box30243_13_gram17_run0.bind (run row30243Orientation.signs 11 0xa574a564647354737453546174a0431064ba40a7a086)) = box30243_13_gram17_run32 := by decide +kernel

private theorem box30243_13_gram17_run : box30243_13_gram9_right.bind (run row30243Orientation.signs 43 0xa574a564647354737453546174a0431064ba40a7a086a084a67386738073706376537681a381a0816051a341a0416531803150316130b497a1868175a1748653845374537153615360535043a6816531543140316130) = box30243_13_gram17_run32 :=
  run_from_eq row30243Orientation.signs 32 11 0xa574a564647354737453546174a0431064ba40a7a086a084a67386738073706376537681a381a0816051a341a0416531803150316130b497a1868175a1748653845374537153615360535043a6816531543140316130 box30243_13_gram17_run0_eq (box30243_13_gram17_run32_eq)

def box30243_13_gram17 : Tree 12 := .close 43 0xa574a564647354737453546174a0431064ba40a7a086a084a67386738073706376537681a381a0816051a341a0416531803150316130b497a1868175a1748653845374537153615360535043a6816531543140316130
private theorem box30243_13_gram17_checked : box30243_13_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram17_run (by decide +kernel)

def box30243_13_gram9 : Tree 12 := .split 2 0x64304031 1 3 (55703525120070) box30243_13_gram10 box30243_13_gram17
private theorem box30243_13_gram9_checked : box30243_13_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram9_run box30243_13_gram9_left_eq box30243_13_gram9_right_eq box30243_13_gram10_checked box30243_13_gram17_checked

private def box30243_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram8_right.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_13_gram18_run0 : Option (Grid 12) := box30243_13_gram18_run0Rows.map Grid.ofRows
private theorem box30243_13_gram18_run0_eq : (box30243_13_gram8_right.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_13_gram18_run0 := by decide +kernel

private theorem box30243_13_gram18_run : box30243_13_gram8_right.bind (run row30243Orientation.signs 2 0x64304031) = box30243_13_gram18_run0 :=
  box30243_13_gram18_run0_eq

private def box30243_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram18_run0 0 0 1 3 (55703525120070) false).map Grid.toRows)
private def box30243_13_gram18_left : Option (Grid 12) := box30243_13_gram18_leftRows.map Grid.ofRows
private theorem box30243_13_gram18_left_eq : splitChild? row30243Orientation.signs box30243_13_gram18_run0 0 0 1 3 (55703525120070) false = box30243_13_gram18_left := by decide +kernel

private def box30243_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram18_run0 0 0 1 3 (55703525120070) true).map Grid.toRows)
private def box30243_13_gram18_right : Option (Grid 12) := box30243_13_gram18_rightRows.map Grid.ofRows
private theorem box30243_13_gram18_right_eq : splitChild? row30243Orientation.signs box30243_13_gram18_run0 0 0 1 3 (55703525120070) true = box30243_13_gram18_right := by decide +kernel

private def box30243_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram18_left.bind (run row30243Orientation.signs 4 0x8175918484537153))).map Grid.toRows)
private def box30243_13_gram19_run0 : Option (Grid 12) := box30243_13_gram19_run0Rows.map Grid.ofRows
private theorem box30243_13_gram19_run0_eq : (box30243_13_gram18_left.bind (run row30243Orientation.signs 4 0x8175918484537153)) = box30243_13_gram19_run0 := by decide +kernel

private theorem box30243_13_gram19_run : box30243_13_gram18_left.bind (run row30243Orientation.signs 4 0x8175918484537153) = box30243_13_gram19_run0 :=
  box30243_13_gram19_run0_eq

private def box30243_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram19_run0 0 0 3 4 (53808168137524) false).map Grid.toRows)
private def box30243_13_gram19_left : Option (Grid 12) := box30243_13_gram19_leftRows.map Grid.ofRows
private theorem box30243_13_gram19_left_eq : splitChild? row30243Orientation.signs box30243_13_gram19_run0 0 0 3 4 (53808168137524) false = box30243_13_gram19_left := by decide +kernel

private def box30243_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram19_run0 0 0 3 4 (53808168137524) true).map Grid.toRows)
private def box30243_13_gram19_right : Option (Grid 12) := box30243_13_gram19_rightRows.map Grid.ofRows
private theorem box30243_13_gram19_right_eq : splitChild? row30243Orientation.signs box30243_13_gram19_run0 0 0 3 4 (53808168137524) true = box30243_13_gram19_right := by decide +kernel

private def box30243_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram19_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381a354a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_13_gram20_run0 : Option (Grid 12) := box30243_13_gram20_run0Rows.map Grid.ofRows
private theorem box30243_13_gram20_run0_eq : (box30243_13_gram19_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381a354a574a1747453605391435043938154314031)) = box30243_13_gram20_run0 := by decide +kernel

private theorem box30243_13_gram20_run : box30243_13_gram19_left.bind (run row30243Orientation.signs 22 0x914393819143938191439381914393819143938191439381a354a574a1747453605391435043938154314031) = box30243_13_gram20_run0 :=
  box30243_13_gram20_run0_eq

private def box30243_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram20_run0 0 0 1 3 (41692908611199) false).map Grid.toRows)
private def box30243_13_gram20_left : Option (Grid 12) := box30243_13_gram20_leftRows.map Grid.ofRows
private theorem box30243_13_gram20_left_eq : splitChild? row30243Orientation.signs box30243_13_gram20_run0 0 0 1 3 (41692908611199) false = box30243_13_gram20_left := by decide +kernel

private def box30243_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram20_run0 0 0 1 3 (41692908611199) true).map Grid.toRows)
private def box30243_13_gram20_right : Option (Grid 12) := box30243_13_gram20_rightRows.map Grid.ofRows
private theorem box30243_13_gram20_right_eq : splitChild? row30243Orientation.signs box30243_13_gram20_run0 0 0 1 3 (41692908611199) true = box30243_13_gram20_right := by decide +kernel

private def box30243_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram20_left.bind (run row30243Orientation.signs 32 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096baa6b961a8a9b6a9739143978193819631a6b9a9b6b194a354a97391439781a6819381a341a0419631863180318175a574a1747453715391439381543140316130))).map Grid.toRows)
private def box30243_13_gram21_run0 : Option (Grid 12) := box30243_13_gram21_run0Rows.map Grid.ofRows
private theorem box30243_13_gram21_run0_eq : (box30243_13_gram20_left.bind (run row30243Orientation.signs 32 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096baa6b961a8a9b6a9739143978193819631a6b9a9b6b194a354a97391439781a6819381a341a0419631863180318175a574a1747453715391439381543140316130)) = box30243_13_gram21_run0 := by decide +kernel

private def box30243_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram21_run0.bind (run row30243Orientation.signs 22 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096ba))).map Grid.toRows)
private def box30243_13_gram21_run32 : Option (Grid 12) := box30243_13_gram21_run32Rows.map Grid.ofRows
private theorem box30243_13_gram21_run32_eq : (box30243_13_gram21_run0.bind (run row30243Orientation.signs 22 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096ba)) = box30243_13_gram21_run32 := by decide +kernel

private theorem box30243_13_gram21_run : box30243_13_gram20_left.bind (run row30243Orientation.signs 54 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096baa6b961a8a9b6a9739143978193819631a6b9a9b6b194a354a97391439781a6819381a341a0419631863180318175a574a1747453715391439381543140316130) = box30243_13_gram21_run32 :=
  run_from_eq row30243Orientation.signs 32 22 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096baa6b961a8a9b6a9739143978193819631a6b9a9b6b194a354a97391439781a6819381a341a0419631863180318175a574a1747453715391439381543140316130 box30243_13_gram21_run0_eq (box30243_13_gram21_run32_eq)

def box30243_13_gram21 : Tree 12 := .close 54 0xa86186316120a6b961b9b1a961a860a8a9b6a186a086a0747093a973a68193819081963186319031217096baa6b961a8a9b6a9739143978193819631a6b9a9b6b194a354a97391439781a6819381a341a0419631863180318175a574a1747453715391439381543140316130
private theorem box30243_13_gram21_checked : box30243_13_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram21_run (by decide +kernel)

private def box30243_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram20_right.bind (run row30243Orientation.signs 32 0x97b6b7a6b79676a4967376539781a6819381653164316130a6b964b9b4a961a8a9b6a1868175a1746083a6739673867376537453715391438043a981768193816531543140316130))).map Grid.toRows)
private def box30243_13_gram22_run0 : Option (Grid 12) := box30243_13_gram22_run0Rows.map Grid.ofRows
private theorem box30243_13_gram22_run0_eq : (box30243_13_gram20_right.bind (run row30243Orientation.signs 32 0x97b6b7a6b79676a4967376539781a6819381653164316130a6b964b9b4a961a8a9b6a1868175a1746083a6739673867376537453715391438043a981768193816531543140316130)) = box30243_13_gram22_run0 := by decide +kernel

private def box30243_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram22_run0.bind (run row30243Orientation.signs 4 0x97b6b7a6b79676a4))).map Grid.toRows)
private def box30243_13_gram22_run32 : Option (Grid 12) := box30243_13_gram22_run32Rows.map Grid.ofRows
private theorem box30243_13_gram22_run32_eq : (box30243_13_gram22_run0.bind (run row30243Orientation.signs 4 0x97b6b7a6b79676a4)) = box30243_13_gram22_run32 := by decide +kernel

private theorem box30243_13_gram22_run : box30243_13_gram20_right.bind (run row30243Orientation.signs 36 0x97b6b7a6b79676a4967376539781a6819381653164316130a6b964b9b4a961a8a9b6a1868175a1746083a6739673867376537453715391438043a981768193816531543140316130) = box30243_13_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 4 0x97b6b7a6b79676a4967376539781a6819381653164316130a6b964b9b4a961a8a9b6a1868175a1746083a6739673867376537453715391438043a981768193816531543140316130 box30243_13_gram22_run0_eq (box30243_13_gram22_run32_eq)

def box30243_13_gram22 : Tree 12 := .close 36 0x97b6b7a6b79676a4967376539781a6819381653164316130a6b964b9b4a961a8a9b6a1868175a1746083a6739673867376537453715391438043a981768193816531543140316130
private theorem box30243_13_gram22_checked : box30243_13_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram22_run (by decide +kernel)

def box30243_13_gram20 : Tree 12 := .split 22 0x914393819143938191439381914393819143938191439381a354a574a1747453605391435043938154314031 1 3 (41692908611199) box30243_13_gram21 box30243_13_gram22
private theorem box30243_13_gram20_checked : box30243_13_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram20_run box30243_13_gram20_left_eq box30243_13_gram20_right_eq box30243_13_gram21_checked box30243_13_gram22_checked

private def box30243_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram19_right.bind (run row30243Orientation.signs 6 0x914393819143938191439381))).map Grid.toRows)
private def box30243_13_gram23_run0 : Option (Grid 12) := box30243_13_gram23_run0Rows.map Grid.ofRows
private theorem box30243_13_gram23_run0_eq : (box30243_13_gram19_right.bind (run row30243Orientation.signs 6 0x914393819143938191439381)) = box30243_13_gram23_run0 := by decide +kernel

private theorem box30243_13_gram23_run : box30243_13_gram19_right.bind (run row30243Orientation.signs 6 0x914393819143938191439381) = box30243_13_gram23_run0 :=
  box30243_13_gram23_run0_eq

private def box30243_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram23_run0 0 0 1 3 (41692908611199) false).map Grid.toRows)
private def box30243_13_gram23_left : Option (Grid 12) := box30243_13_gram23_leftRows.map Grid.ofRows
private theorem box30243_13_gram23_left_eq : splitChild? row30243Orientation.signs box30243_13_gram23_run0 0 0 1 3 (41692908611199) false = box30243_13_gram23_left := by decide +kernel

private def box30243_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram23_run0 0 0 1 3 (41692908611199) true).map Grid.toRows)
private def box30243_13_gram23_right : Option (Grid 12) := box30243_13_gram23_rightRows.map Grid.ofRows
private theorem box30243_13_gram23_right_eq : splitChild? row30243Orientation.signs box30243_13_gram23_run0 0 0 1 3 (41692908611199) true = box30243_13_gram23_right := by decide +kernel

private def box30243_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram23_left.bind (run row30243Orientation.signs 32 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a9739143978193819631a6b9a9847093a97391439381908196319143849197819381a3549143a6819381a34186318031b4a88175a574a1748453745371539143938154316130))).map Grid.toRows)
private def box30243_13_gram24_run0 : Option (Grid 12) := box30243_13_gram24_run0Rows.map Grid.ofRows
private theorem box30243_13_gram24_run0_eq : (box30243_13_gram23_left.bind (run row30243Orientation.signs 32 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a9739143978193819631a6b9a9847093a97391439381908196319143849197819381a3549143a6819381a34186318031b4a88175a574a1748453745371539143938154316130)) = box30243_13_gram24_run0 := by decide +kernel

private def box30243_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram24_run0.bind (run row30243Orientation.signs 32 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a97391439781))).map Grid.toRows)
private def box30243_13_gram24_run32 : Option (Grid 12) := box30243_13_gram24_run32Rows.map Grid.ofRows
private theorem box30243_13_gram24_run32_eq : (box30243_13_gram24_run0.bind (run row30243Orientation.signs 32 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a97391439781)) = box30243_13_gram24_run32 := by decide +kernel

private def box30243_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram24_run32.bind (run row30243Orientation.signs 15 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8))).map Grid.toRows)
private def box30243_13_gram24_run64 : Option (Grid 12) := box30243_13_gram24_run64Rows.map Grid.ofRows
private theorem box30243_13_gram24_run64_eq : (box30243_13_gram24_run32.bind (run row30243Orientation.signs 15 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8)) = box30243_13_gram24_run64 := by decide +kernel

private theorem box30243_13_gram24_run : box30243_13_gram23_left.bind (run row30243Orientation.signs 79 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a9739143978193819631a6b9a9847093a97391439381908196319143849197819381a3549143a6819381a34186318031b4a88175a574a1748453745371539143938154316130) = box30243_13_gram24_run64 :=
  run_from_eq row30243Orientation.signs 32 47 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a9739143978193819631a6b9a9847093a97391439381908196319143849197819381a3549143a6819381a34186318031b4a88175a574a1748453745371539143938154316130 box30243_13_gram24_run0_eq (run_from_eq row30243Orientation.signs 32 15 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a97391439781 box30243_13_gram24_run32_eq (box30243_13_gram24_run64_eq))

private def box30243_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram24_run64 0 0 3 4 (62427713565193) false).map Grid.toRows)
private def box30243_13_gram24_left : Option (Grid 12) := box30243_13_gram24_leftRows.map Grid.ofRows
private theorem box30243_13_gram24_left_eq : splitChild? row30243Orientation.signs box30243_13_gram24_run64 0 0 3 4 (62427713565193) false = box30243_13_gram24_left := by decide +kernel

private def box30243_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram24_run64 0 0 3 4 (62427713565193) true).map Grid.toRows)
private def box30243_13_gram24_right : Option (Grid 12) := box30243_13_gram24_rightRows.map Grid.ofRows
private theorem box30243_13_gram24_right_eq : splitChild? row30243Orientation.signs box30243_13_gram24_run64 0 0 3 4 (62427713565193) true = box30243_13_gram24_right := by decide +kernel

private def box30243_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram24_left.bind (run row30243Orientation.signs 19 0xa9b6a974a68196318631612096baa6b961a89785a974a1747453954391436043643154314031))).map Grid.toRows)
private def box30243_13_gram25_run0 : Option (Grid 12) := box30243_13_gram25_run0Rows.map Grid.ofRows
private theorem box30243_13_gram25_run0_eq : (box30243_13_gram24_left.bind (run row30243Orientation.signs 19 0xa9b6a974a68196318631612096baa6b961a89785a974a1747453954391436043643154314031)) = box30243_13_gram25_run0 := by decide +kernel

private theorem box30243_13_gram25_run : box30243_13_gram24_left.bind (run row30243Orientation.signs 19 0xa9b6a974a68196318631612096baa6b961a89785a974a1747453954391436043643154314031) = box30243_13_gram25_run0 :=
  box30243_13_gram25_run0_eq

def box30243_13_gram25 : Tree 12 := .close 19 0xa9b6a974a68196318631612096baa6b961a89785a974a1747453954391436043643154314031
private theorem box30243_13_gram25_checked : box30243_13_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram25_run (by decide +kernel)

private def box30243_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram24_right.bind (run row30243Orientation.signs 32 0xa197a9b69785a974a1747483a65395439143654284919381963142706120421096ba64baa6b9b4a861a8a9b69785a394a974a574a17470937483845374539543654391436043a681904196318631643154314031))).map Grid.toRows)
private def box30243_13_gram26_run0 : Option (Grid 12) := box30243_13_gram26_run0Rows.map Grid.ofRows
private theorem box30243_13_gram26_run0_eq : (box30243_13_gram24_right.bind (run row30243Orientation.signs 32 0xa197a9b69785a974a1747483a65395439143654284919381963142706120421096ba64baa6b9b4a861a8a9b69785a394a974a574a17470937483845374539543654391436043a681904196318631643154314031)) = box30243_13_gram26_run0 := by decide +kernel

private def box30243_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram26_run0.bind (run row30243Orientation.signs 10 0xa197a9b69785a974a1747483a653954391436542))).map Grid.toRows)
private def box30243_13_gram26_run32 : Option (Grid 12) := box30243_13_gram26_run32Rows.map Grid.ofRows
private theorem box30243_13_gram26_run32_eq : (box30243_13_gram26_run0.bind (run row30243Orientation.signs 10 0xa197a9b69785a974a1747483a653954391436542)) = box30243_13_gram26_run32 := by decide +kernel

private theorem box30243_13_gram26_run : box30243_13_gram24_right.bind (run row30243Orientation.signs 42 0xa197a9b69785a974a1747483a65395439143654284919381963142706120421096ba64baa6b9b4a861a8a9b69785a394a974a574a17470937483845374539543654391436043a681904196318631643154314031) = box30243_13_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 10 0xa197a9b69785a974a1747483a65395439143654284919381963142706120421096ba64baa6b9b4a861a8a9b69785a394a974a574a17470937483845374539543654391436043a681904196318631643154314031 box30243_13_gram26_run0_eq (box30243_13_gram26_run32_eq)

def box30243_13_gram26 : Tree 12 := .close 42 0xa197a9b69785a974a1747483a65395439143654284919381963142706120421096ba64baa6b9b4a861a8a9b69785a394a974a574a17470937483845374539543654391436043a681904196318631643154314031
private theorem box30243_13_gram26_checked : box30243_13_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram26_run (by decide +kernel)

def box30243_13_gram24 : Tree 12 := .split 79 0xa6b964b961a8a9b6a68196318631a6b961a8a9b6a68196318631a6b961a8a9b6a97360539781a68196318631a6b961a8a9b6a6819381963186319531a6b961a85087a9b68491a681963186312170a6b961a8a9b6a6b9a9b6a9739143978193819631a6b9a9847093a97391439381908196319143849197819381a3549143a6819381a34186318031b4a88175a574a1748453745371539143938154316130 3 4 (62427713565193) box30243_13_gram25 box30243_13_gram26
private theorem box30243_13_gram24_checked : box30243_13_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram24_run box30243_13_gram24_left_eq box30243_13_gram24_right_eq box30243_13_gram25_checked box30243_13_gram26_checked

private def box30243_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram23_right.bind (run row30243Orientation.signs 26 0x91a7a197a9b6a1869673867376539781a6819381653161308175a174608386737653745371539143768193816531543180316130))).map Grid.toRows)
private def box30243_13_gram27_run0 : Option (Grid 12) := box30243_13_gram27_run0Rows.map Grid.ofRows
private theorem box30243_13_gram27_run0_eq : (box30243_13_gram23_right.bind (run row30243Orientation.signs 26 0x91a7a197a9b6a1869673867376539781a6819381653161308175a174608386737653745371539143768193816531543180316130)) = box30243_13_gram27_run0 := by decide +kernel

private theorem box30243_13_gram27_run : box30243_13_gram23_right.bind (run row30243Orientation.signs 26 0x91a7a197a9b6a1869673867376539781a6819381653161308175a174608386737653745371539143768193816531543180316130) = box30243_13_gram27_run0 :=
  box30243_13_gram27_run0_eq

def box30243_13_gram27 : Tree 12 := .close 26 0x91a7a197a9b6a1869673867376539781a6819381653161308175a174608386737653745371539143768193816531543180316130
private theorem box30243_13_gram27_checked : box30243_13_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram27_run (by decide +kernel)

def box30243_13_gram23 : Tree 12 := .split 6 0x914393819143938191439381 1 3 (41692908611199) box30243_13_gram24 box30243_13_gram27
private theorem box30243_13_gram23_checked : box30243_13_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram23_run box30243_13_gram23_left_eq box30243_13_gram23_right_eq box30243_13_gram24_checked box30243_13_gram27_checked

def box30243_13_gram19 : Tree 12 := .split 4 0x8175918484537153 3 4 (53808168137524) box30243_13_gram20 box30243_13_gram23
private theorem box30243_13_gram19_checked : box30243_13_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram19_run box30243_13_gram19_left_eq box30243_13_gram19_right_eq box30243_13_gram20_checked box30243_13_gram23_checked

private def box30243_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram18_right.bind (run row30243Orientation.signs 28 0xb47664bab47664bab476a186a681b786a18681758673716376537681653164316130b4977453645371536153605350436531543140316130))).map Grid.toRows)
private def box30243_13_gram28_run0 : Option (Grid 12) := box30243_13_gram28_run0Rows.map Grid.ofRows
private theorem box30243_13_gram28_run0_eq : (box30243_13_gram18_right.bind (run row30243Orientation.signs 28 0xb47664bab47664bab476a186a681b786a18681758673716376537681653164316130b4977453645371536153605350436531543140316130)) = box30243_13_gram28_run0 := by decide +kernel

private theorem box30243_13_gram28_run : box30243_13_gram18_right.bind (run row30243Orientation.signs 28 0xb47664bab47664bab476a186a681b786a18681758673716376537681653164316130b4977453645371536153605350436531543140316130) = box30243_13_gram28_run0 :=
  box30243_13_gram28_run0_eq

private def box30243_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram28_run0 0 0 3 4 (53808168137524) false).map Grid.toRows)
private def box30243_13_gram28_left : Option (Grid 12) := box30243_13_gram28_leftRows.map Grid.ofRows
private theorem box30243_13_gram28_left_eq : splitChild? row30243Orientation.signs box30243_13_gram28_run0 0 0 3 4 (53808168137524) false = box30243_13_gram28_left := by decide +kernel

private def box30243_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram28_run0 0 0 3 4 (53808168137524) true).map Grid.toRows)
private def box30243_13_gram28_right : Option (Grid 12) := box30243_13_gram28_rightRows.map Grid.ofRows
private theorem box30243_13_gram28_right_eq : splitChild? row30243Orientation.signs box30243_13_gram28_run0 0 0 3 4 (53808168137524) true = box30243_13_gram28_right := by decide +kernel

private def box30243_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram28_left.bind (run row30243Orientation.signs 24 0x84b9b498b4a6b873a6738453b8615461b361a341613064bab476b37681753175b1a471a4a174a6737453a34164315431))).map Grid.toRows)
private def box30243_13_gram29_run0 : Option (Grid 12) := box30243_13_gram29_run0Rows.map Grid.ofRows
private theorem box30243_13_gram29_run0_eq : (box30243_13_gram28_left.bind (run row30243Orientation.signs 24 0x84b9b498b4a6b873a6738453b8615461b361a341613064bab476b37681753175b1a471a4a174a6737453a34164315431)) = box30243_13_gram29_run0 := by decide +kernel

private theorem box30243_13_gram29_run : box30243_13_gram28_left.bind (run row30243Orientation.signs 24 0x84b9b498b4a6b873a6738453b8615461b361a341613064bab476b37681753175b1a471a4a174a6737453a34164315431) = box30243_13_gram29_run0 :=
  box30243_13_gram29_run0_eq

def box30243_13_gram29 : Tree 12 := .close 24 0x84b9b498b4a6b873a6738453b8615461b361a341613064bab476b37681753175b1a471a4a174a6737453a34164315431
private theorem box30243_13_gram29_checked : box30243_13_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram29_run (by decide +kernel)

private def box30243_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram28_right.bind (run row30243Orientation.signs 10 0x86b99681b861b1a4b4769184a174845374535431))).map Grid.toRows)
private def box30243_13_gram30_run0 : Option (Grid 12) := box30243_13_gram30_run0Rows.map Grid.ofRows
private theorem box30243_13_gram30_run0_eq : (box30243_13_gram28_right.bind (run row30243Orientation.signs 10 0x86b99681b861b1a4b4769184a174845374535431)) = box30243_13_gram30_run0 := by decide +kernel

private theorem box30243_13_gram30_run : box30243_13_gram28_right.bind (run row30243Orientation.signs 10 0x86b99681b861b1a4b4769184a174845374535431) = box30243_13_gram30_run0 :=
  box30243_13_gram30_run0_eq

def box30243_13_gram30 : Tree 12 := .close 10 0x86b99681b861b1a4b4769184a174845374535431
private theorem box30243_13_gram30_checked : box30243_13_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram30_run (by decide +kernel)

def box30243_13_gram28 : Tree 12 := .split 28 0xb47664bab47664bab476a186a681b786a18681758673716376537681653164316130b4977453645371536153605350436531543140316130 3 4 (53808168137524) box30243_13_gram29 box30243_13_gram30
private theorem box30243_13_gram28_checked : box30243_13_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram28_run box30243_13_gram28_left_eq box30243_13_gram28_right_eq box30243_13_gram29_checked box30243_13_gram30_checked

def box30243_13_gram18 : Tree 12 := .split 2 0x64304031 1 3 (55703525120070) box30243_13_gram19 box30243_13_gram28
private theorem box30243_13_gram18_checked : box30243_13_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram18_run box30243_13_gram18_left_eq box30243_13_gram18_right_eq box30243_13_gram19_checked box30243_13_gram28_checked

def box30243_13_gram8 : Tree 12 := .split 1 0x7183 3 4 (36569077282185) box30243_13_gram9 box30243_13_gram18
private theorem box30243_13_gram8_checked : box30243_13_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram8_run box30243_13_gram8_left_eq box30243_13_gram8_right_eq box30243_13_gram9_checked box30243_13_gram18_checked

private def box30243_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram7_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130))).map Grid.toRows)
private def box30243_13_gram31_run0 : Option (Grid 12) := box30243_13_gram31_run0Rows.map Grid.ofRows
private theorem box30243_13_gram31_run0_eq : (box30243_13_gram7_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130)) = box30243_13_gram31_run0 := by decide +kernel

private theorem box30243_13_gram31_run : box30243_13_gram7_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130) = box30243_13_gram31_run0 :=
  box30243_13_gram31_run0_eq

def box30243_13_gram31 : Tree 12 := .close 12 0x312032103287218771867285826571638653615365316130
private theorem box30243_13_gram31_checked : box30243_13_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram31_run (by decide +kernel)

def box30243_13_gram7 : Tree 12 := .split 0 0x0 1 3 (83724758137813) box30243_13_gram8 box30243_13_gram31
theorem box30243_13_gram7_checked : box30243_13_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram7_run box30243_13_gram7_left_eq box30243_13_gram7_right_eq box30243_13_gram8_checked box30243_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
