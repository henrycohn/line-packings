module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_12_gram85_run : box27970_12_gram84_left.bind (run row27970Orientation.signs 0 0x0) = box27970_12_gram84_left :=
  run_from_zero row27970Orientation.signs 0 box27970_12_gram84_left

private def box27970_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram84_left 0 0 1 11 (91936278800453) false).map Grid.toRows)
private def box27970_12_gram85_left : Option (Grid 12) := box27970_12_gram85_leftRows.map Grid.ofRows
private theorem box27970_12_gram85_left_eq : splitChild? row27970Orientation.signs box27970_12_gram84_left 0 0 1 11 (91936278800453) false = box27970_12_gram85_left := by decide +kernel

private def box27970_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram84_left 0 0 1 11 (91936278800453) true).map Grid.toRows)
private def box27970_12_gram85_right : Option (Grid 12) := box27970_12_gram85_rightRows.map Grid.ofRows
private theorem box27970_12_gram85_right_eq : splitChild? row27970Orientation.signs box27970_12_gram84_left 0 0 1 11 (91936278800453) true = box27970_12_gram85_right := by decide +kernel

private def box27970_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram85_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451))).map Grid.toRows)
private def box27970_12_gram86_run0 : Option (Grid 12) := box27970_12_gram86_run0Rows.map Grid.ofRows
private theorem box27970_12_gram86_run0_eq : (box27970_12_gram85_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451)) = box27970_12_gram86_run0 := by decide +kernel

private theorem box27970_12_gram86_run : box27970_12_gram85_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451) = box27970_12_gram86_run0 :=
  box27970_12_gram86_run0_eq

private def box27970_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram86_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box27970_12_gram86_left : Option (Grid 12) := box27970_12_gram86_leftRows.map Grid.ofRows
private theorem box27970_12_gram86_left_eq : splitChild? row27970Orientation.signs box27970_12_gram86_run0 0 0 3 11 (-106214206428788) false = box27970_12_gram86_left := by decide +kernel

private def box27970_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram86_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box27970_12_gram86_right : Option (Grid 12) := box27970_12_gram86_rightRows.map Grid.ofRows
private theorem box27970_12_gram86_right_eq : splitChild? row27970Orientation.signs box27970_12_gram86_run0 0 0 3 11 (-106214206428788) true = box27970_12_gram86_right := by decide +kernel

private def box27970_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram86_left.bind (run row27970Orientation.signs 5 0xa093b04363b943b898b3))).map Grid.toRows)
private def box27970_12_gram87_run0 : Option (Grid 12) := box27970_12_gram87_run0Rows.map Grid.ofRows
private theorem box27970_12_gram87_run0_eq : (box27970_12_gram86_left.bind (run row27970Orientation.signs 5 0xa093b04363b943b898b3)) = box27970_12_gram87_run0 := by decide +kernel

private theorem box27970_12_gram87_run : box27970_12_gram86_left.bind (run row27970Orientation.signs 5 0xa093b04363b943b898b3) = box27970_12_gram87_run0 :=
  box27970_12_gram87_run0_eq

private def box27970_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram87_run0 0 0 1 11 (81044925914454) false).map Grid.toRows)
private def box27970_12_gram87_left : Option (Grid 12) := box27970_12_gram87_leftRows.map Grid.ofRows
private theorem box27970_12_gram87_left_eq : splitChild? row27970Orientation.signs box27970_12_gram87_run0 0 0 1 11 (81044925914454) false = box27970_12_gram87_left := by decide +kernel

private def box27970_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram87_run0 0 0 1 11 (81044925914454) true).map Grid.toRows)
private def box27970_12_gram87_right : Option (Grid 12) := box27970_12_gram87_rightRows.map Grid.ofRows
private theorem box27970_12_gram87_right_eq : splitChild? row27970Orientation.signs box27970_12_gram87_run0 0 0 1 11 (81044925914454) true = box27970_12_gram87_right := by decide +kernel

private def box27970_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram87_left.bind (run row27970Orientation.signs 24 0x3210527373b875b4b78121b0a39571b480b4b27495b3968340b1b7815341b03142b063b4b04384b143b152b1b451b031))).map Grid.toRows)
private def box27970_12_gram88_run0 : Option (Grid 12) := box27970_12_gram88_run0Rows.map Grid.ofRows
private theorem box27970_12_gram88_run0_eq : (box27970_12_gram87_left.bind (run row27970Orientation.signs 24 0x3210527373b875b4b78121b0a39571b480b4b27495b3968340b1b7815341b03142b063b4b04384b143b152b1b451b031)) = box27970_12_gram88_run0 := by decide +kernel

private theorem box27970_12_gram88_run : box27970_12_gram87_left.bind (run row27970Orientation.signs 24 0x3210527373b875b4b78121b0a39571b480b4b27495b3968340b1b7815341b03142b063b4b04384b143b152b1b451b031) = box27970_12_gram88_run0 :=
  box27970_12_gram88_run0_eq

private def box27970_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram88_run0 0 0 3 11 (-111901781067669) false).map Grid.toRows)
private def box27970_12_gram88_left : Option (Grid 12) := box27970_12_gram88_leftRows.map Grid.ofRows
private theorem box27970_12_gram88_left_eq : splitChild? row27970Orientation.signs box27970_12_gram88_run0 0 0 3 11 (-111901781067669) false = box27970_12_gram88_left := by decide +kernel

private def box27970_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram88_run0 0 0 3 11 (-111901781067669) true).map Grid.toRows)
private def box27970_12_gram88_right : Option (Grid 12) := box27970_12_gram88_rightRows.map Grid.ofRows
private theorem box27970_12_gram88_right_eq : splitChild? row27970Orientation.signs box27970_12_gram88_run0 0 0 3 11 (-111901781067669) true = box27970_12_gram88_right := by decide +kernel

private def box27970_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram88_left.bind (run row27970Orientation.signs 31 0x90a4a062a2b094a0ba9060b2a062b26194b02190923060b992a6a09561b461b396839083a25363b9a39563b498b395b364b391b380b360b253b150b1b031))).map Grid.toRows)
private def box27970_12_gram89_run0 : Option (Grid 12) := box27970_12_gram89_run0Rows.map Grid.ofRows
private theorem box27970_12_gram89_run0_eq : (box27970_12_gram88_left.bind (run row27970Orientation.signs 31 0x90a4a062a2b094a0ba9060b2a062b26194b02190923060b992a6a09561b461b396839083a25363b9a39563b498b395b364b391b380b360b253b150b1b031)) = box27970_12_gram89_run0 := by decide +kernel

private theorem box27970_12_gram89_run : box27970_12_gram88_left.bind (run row27970Orientation.signs 31 0x90a4a062a2b094a0ba9060b2a062b26194b02190923060b992a6a09561b461b396839083a25363b9a39563b498b395b364b391b380b360b253b150b1b031) = box27970_12_gram89_run0 :=
  box27970_12_gram89_run0_eq

def box27970_12_gram89 : Tree 12 := .close 31 0x90a4a062a2b094a0ba9060b2a062b26194b02190923060b992a6a09561b461b396839083a25363b9a39563b498b395b364b391b380b360b253b150b1b031
private theorem box27970_12_gram89_checked : box27970_12_gram89.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram89_run (by decide +kernel)

private def box27970_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram88_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a55274a25352b1978192b042b021b052909720321097b8b2a692a691b3ba9396839083a25352b170b1b7819281827152b021b063b991b8b2a6a39592b498b395b394b391b381b380b3a253ba4353b143b150b1b031))).map Grid.toRows)
private def box27970_12_gram90_run0 : Option (Grid 12) := box27970_12_gram90_run0Rows.map Grid.ofRows
private theorem box27970_12_gram90_run0_eq : (box27970_12_gram88_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a55274a25352b1978192b042b021b052909720321097b8b2a692a691b3ba9396839083a25352b170b1b7819281827152b021b063b991b8b2a6a39592b498b395b394b391b381b380b3a253ba4353b143b150b1b031)) = box27970_12_gram90_run0 := by decide +kernel

private def box27970_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram90_run0.bind (run row27970Orientation.signs 15 0x312032b92197b2a692a55274a25352b1978192b042b021b0529097203210))).map Grid.toRows)
private def box27970_12_gram90_run32 : Option (Grid 12) := box27970_12_gram90_run32Rows.map Grid.ofRows
private theorem box27970_12_gram90_run32_eq : (box27970_12_gram90_run0.bind (run row27970Orientation.signs 15 0x312032b92197b2a692a55274a25352b1978192b042b021b0529097203210)) = box27970_12_gram90_run32 := by decide +kernel

private theorem box27970_12_gram90_run : box27970_12_gram88_right.bind (run row27970Orientation.signs 47 0x312032b92197b2a692a55274a25352b1978192b042b021b052909720321097b8b2a692a691b3ba9396839083a25352b170b1b7819281827152b021b063b991b8b2a6a39592b498b395b394b391b381b380b3a253ba4353b143b150b1b031) = box27970_12_gram90_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0x312032b92197b2a692a55274a25352b1978192b042b021b052909720321097b8b2a692a691b3ba9396839083a25352b170b1b7819281827152b021b063b991b8b2a6a39592b498b395b394b391b381b380b3a253ba4353b143b150b1b031 box27970_12_gram90_run0_eq (box27970_12_gram90_run32_eq)

def box27970_12_gram90 : Tree 12 := .close 47 0x312032b92197b2a692a55274a25352b1978192b042b021b052909720321097b8b2a692a691b3ba9396839083a25352b170b1b7819281827152b021b063b991b8b2a6a39592b498b395b394b391b381b380b3a253ba4353b143b150b1b031
private theorem box27970_12_gram90_checked : box27970_12_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram90_run (by decide +kernel)

def box27970_12_gram88 : Tree 12 := .split 24 0x3210527373b875b4b78121b0a39571b480b4b27495b3968340b1b7815341b03142b063b4b04384b143b152b1b451b031 3 11 (-111901781067669) box27970_12_gram89 box27970_12_gram90
private theorem box27970_12_gram88_checked : box27970_12_gram88.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram88_run box27970_12_gram88_left_eq box27970_12_gram88_right_eq box27970_12_gram89_checked box27970_12_gram90_checked

private def box27970_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram87_right.bind (run row27970Orientation.signs 32 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b696b365b361b38593754194b063b997b8a39575b471b495b396839083a05350b1b7818271b7415341b041403143b863b471b480b491b384b143b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram91_run0 : Option (Grid 12) := box27970_12_gram91_run0Rows.map Grid.ofRows
private theorem box27970_12_gram91_run0_eq : (box27970_12_gram87_right.bind (run row27970Orientation.signs 32 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b696b365b361b38593754194b063b997b8a39575b471b495b396839083a05350b1b7818271b7415341b041403143b863b471b480b491b384b143b1b781b451b031)) = box27970_12_gram91_run0 := by decide +kernel

private def box27970_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram91_run0.bind (run row27970Orientation.signs 28 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b6))).map Grid.toRows)
private def box27970_12_gram91_run32 : Option (Grid 12) := box27970_12_gram91_run32Rows.map Grid.ofRows
private theorem box27970_12_gram91_run32_eq : (box27970_12_gram91_run0.bind (run row27970Orientation.signs 28 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b6)) = box27970_12_gram91_run32 := by decide +kernel

private theorem box27970_12_gram91_run : box27970_12_gram87_right.bind (run row27970Orientation.signs 60 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b696b365b361b38593754194b063b997b8a39575b471b495b396839083a05350b1b7818271b7415341b041403143b863b471b480b491b384b143b1b781b451b031) = box27970_12_gram91_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b696b365b361b38593754194b063b997b8a39575b471b495b396839083a05350b1b7818271b7415341b041403143b863b471b480b491b384b143b1b781b451b031 box27970_12_gram91_run0_eq (box27970_12_gram91_run32_eq)

def box27970_12_gram91 : Tree 12 := .close 60 0x43b994a0a062a25360b25290321092a65274a253605342b1b26175412190528792a665b471b461b4a253925364b1b781827192b7528752b696b365b361b38593754194b063b997b8a39575b471b495b396839083a05350b1b7818271b7415341b041403143b863b471b480b491b384b143b1b781b451b031
private theorem box27970_12_gram91_checked : box27970_12_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram91_run (by decide +kernel)

def box27970_12_gram87 : Tree 12 := .split 5 0xa093b04363b943b898b3 1 11 (81044925914454) box27970_12_gram88 box27970_12_gram91
private theorem box27970_12_gram87_checked : box27970_12_gram87.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram87_run box27970_12_gram87_left_eq box27970_12_gram87_right_eq box27970_12_gram88_checked box27970_12_gram91_checked

private def box27970_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram86_right.bind (run row27970Orientation.signs 7 0xa893a093a395534198b3b04343b1))).map Grid.toRows)
private def box27970_12_gram92_run0 : Option (Grid 12) := box27970_12_gram92_run0Rows.map Grid.ofRows
private theorem box27970_12_gram92_run0_eq : (box27970_12_gram86_right.bind (run row27970Orientation.signs 7 0xa893a093a395534198b3b04343b1)) = box27970_12_gram92_run0 := by decide +kernel

private theorem box27970_12_gram92_run : box27970_12_gram86_right.bind (run row27970Orientation.signs 7 0xa893a093a395534198b3b04343b1) = box27970_12_gram92_run0 :=
  box27970_12_gram92_run0_eq

private def box27970_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram92_run0 0 0 1 11 (81044925914454) false).map Grid.toRows)
private def box27970_12_gram92_left : Option (Grid 12) := box27970_12_gram92_leftRows.map Grid.ofRows
private theorem box27970_12_gram92_left_eq : splitChild? row27970Orientation.signs box27970_12_gram92_run0 0 0 1 11 (81044925914454) false = box27970_12_gram92_left := by decide +kernel

private def box27970_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram92_run0 0 0 1 11 (81044925914454) true).map Grid.toRows)
private def box27970_12_gram92_right : Option (Grid 12) := box27970_12_gram92_rightRows.map Grid.ofRows
private theorem box27970_12_gram92_right_eq : splitChild? row27970Orientation.signs box27970_12_gram92_run0 0 0 1 11 (81044925914454) true = box27970_12_gram92_right := by decide +kernel

private def box27970_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram92_left.bind (run row27970Orientation.signs 32 0xb0a4a0b2ba62b281a281827121b0b2a68193a253a053a14352b152b021b03210a8b9a3b9b2a691b3ba53a253ba4352b021b091b8a395b27495b381b353b143b152b150b140b1b451b031))).map Grid.toRows)
private def box27970_12_gram93_run0 : Option (Grid 12) := box27970_12_gram93_run0Rows.map Grid.ofRows
private theorem box27970_12_gram93_run0_eq : (box27970_12_gram92_left.bind (run row27970Orientation.signs 32 0xb0a4a0b2ba62b281a281827121b0b2a68193a253a053a14352b152b021b03210a8b9a3b9b2a691b3ba53a253ba4352b021b091b8a395b27495b381b353b143b152b150b140b1b451b031)) = box27970_12_gram93_run0 := by decide +kernel

private def box27970_12_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram93_run0.bind (run row27970Orientation.signs 5 0xb0a4a0b2ba62b281a281))).map Grid.toRows)
private def box27970_12_gram93_run32 : Option (Grid 12) := box27970_12_gram93_run32Rows.map Grid.ofRows
private theorem box27970_12_gram93_run32_eq : (box27970_12_gram93_run0.bind (run row27970Orientation.signs 5 0xb0a4a0b2ba62b281a281)) = box27970_12_gram93_run32 := by decide +kernel

private theorem box27970_12_gram93_run : box27970_12_gram92_left.bind (run row27970Orientation.signs 37 0xb0a4a0b2ba62b281a281827121b0b2a68193a253a053a14352b152b021b03210a8b9a3b9b2a691b3ba53a253ba4352b021b091b8a395b27495b381b353b143b152b150b140b1b451b031) = box27970_12_gram93_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0xb0a4a0b2ba62b281a281827121b0b2a68193a253a053a14352b152b021b03210a8b9a3b9b2a691b3ba53a253ba4352b021b091b8a395b27495b381b353b143b152b150b140b1b451b031 box27970_12_gram93_run0_eq (box27970_12_gram93_run32_eq)

def box27970_12_gram93 : Tree 12 := .close 37 0xb0a4a0b2ba62b281a281827121b0b2a68193a253a053a14352b152b021b03210a8b9a3b9b2a691b3ba53a253ba4352b021b091b8a395b27495b381b353b143b152b150b140b1b451b031
private theorem box27970_12_gram93_checked : box27970_12_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram93_run (by decide +kernel)

private def box27970_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram92_right.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b385b364b381b39083b781b7417541534142b021b0a8b963b994b896b485b475b463b481b471b480b4b27494b391b3ba4384b143b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram94_run0 : Option (Grid 12) := box27970_12_gram94_run0Rows.map Grid.ofRows
private theorem box27970_12_gram94_run0_eq : (box27970_12_gram92_right.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b385b364b381b39083b781b7417541534142b021b0a8b963b994b896b485b475b463b481b471b480b4b27494b391b3ba4384b143b142b150b140b1b781b451b031)) = box27970_12_gram94_run0 := by decide +kernel

private def box27970_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram94_run0.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b3))).map Grid.toRows)
private def box27970_12_gram94_run32 : Option (Grid 12) := box27970_12_gram94_run32Rows.map Grid.ofRows
private theorem box27970_12_gram94_run32_eq : (box27970_12_gram94_run0.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b3)) = box27970_12_gram94_run32 := by decide +kernel

private def box27970_12_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram94_run32.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a2536053))).map Grid.toRows)
private def box27970_12_gram94_run64 : Option (Grid 12) := box27970_12_gram94_run64Rows.map Grid.ofRows
private theorem box27970_12_gram94_run64_eq : (box27970_12_gram94_run32.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a2536053)) = box27970_12_gram94_run64 := by decide +kernel

private def box27970_12_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram94_run64.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a062))).map Grid.toRows)
private def box27970_12_gram94_run96 : Option (Grid 12) := box27970_12_gram94_run96Rows.map Grid.ofRows
private theorem box27970_12_gram94_run96_eq : (box27970_12_gram94_run64.bind (run row27970Orientation.signs 32 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a062)) = box27970_12_gram94_run96 := by decide +kernel

private def box27970_12_gram94_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram94_run96.bind (run row27970Orientation.signs 23 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9))).map Grid.toRows)
private def box27970_12_gram94_run128 : Option (Grid 12) := box27970_12_gram94_run128Rows.map Grid.ofRows
private theorem box27970_12_gram94_run128_eq : (box27970_12_gram94_run96.bind (run row27970Orientation.signs 23 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9)) = box27970_12_gram94_run128 := by decide +kernel

private theorem box27970_12_gram94_run : box27970_12_gram92_right.bind (run row27970Orientation.signs 151 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b385b364b381b39083b781b7417541534142b021b0a8b963b994b896b485b475b463b481b471b480b4b27494b391b3ba4384b143b142b150b140b1b781b451b031) = box27970_12_gram94_run128 :=
  run_from_eq row27970Orientation.signs 32 119 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b385b364b381b39083b781b7417541534142b021b0a8b963b994b896b485b475b463b481b471b480b4b27494b391b3ba4384b143b142b150b140b1b781b451b031 box27970_12_gram94_run0_eq (run_from_eq row27970Orientation.signs 32 87 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b3 box27970_12_gram94_run32_eq (run_from_eq row27970Orientation.signs 32 55 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a2536053 box27970_12_gram94_run64_eq (run_from_eq row27970Orientation.signs 32 23 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a062 box27970_12_gram94_run96_eq (box27970_12_gram94_run128_eq))))

def box27970_12_gram94 : Tree 12 := .close 151 0xa53232712130a3b932b973b85297b2a692a55274a25352b142b192818271b7219721ba90ba4021303210a3b932b9b2a692a55274a253a053a06252b142b1927142b021b0ba90ba403210a3b997b8b2a65274a25360b2a06252b142b142b021b0ba403210b2a671b45274a253a06252b142b142b021b05290ba403210b2a692a6a2536053a06252b1b78121b05290ba403210b2a692a665b4a2539253a06252b121b0321064a8b2a65274a253605352b1754142b021b03210a8b9b2a665b492b471b4527465b3a893ba53a253a05352b1b781754142b021b0321063b991b864a8a895a39596b471b4b274527495b385b364b381b39083b781b7417541534142b021b0a8b963b994b896b485b475b463b481b471b480b4b27494b391b3ba4384b143b142b150b140b1b781b451b031
private theorem box27970_12_gram94_checked : box27970_12_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram94_run (by decide +kernel)

def box27970_12_gram92 : Tree 12 := .split 7 0xa893a093a395534198b3b04343b1 1 11 (81044925914454) box27970_12_gram93 box27970_12_gram94
private theorem box27970_12_gram92_checked : box27970_12_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram92_run box27970_12_gram92_left_eq box27970_12_gram92_right_eq box27970_12_gram93_checked box27970_12_gram94_checked

def box27970_12_gram86 : Tree 12 := .split 4 0x43b871b4b781b451 3 11 (-106214206428788) box27970_12_gram87 box27970_12_gram92
private theorem box27970_12_gram86_checked : box27970_12_gram86.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram86_run box27970_12_gram86_left_eq box27970_12_gram86_right_eq box27970_12_gram87_checked box27970_12_gram92_checked

private def box27970_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram85_right.bind (run row27970Orientation.signs 22 0x97b873b8b7818271754171b4b78171b4b274b78171b4b781b7415341b04143b885b475b471b443b1b781b451))).map Grid.toRows)
private def box27970_12_gram95_run0 : Option (Grid 12) := box27970_12_gram95_run0Rows.map Grid.ofRows
private theorem box27970_12_gram95_run0_eq : (box27970_12_gram85_right.bind (run row27970Orientation.signs 22 0x97b873b8b7818271754171b4b78171b4b274b78171b4b781b7415341b04143b885b475b471b443b1b781b451)) = box27970_12_gram95_run0 := by decide +kernel

private theorem box27970_12_gram95_run : box27970_12_gram85_right.bind (run row27970Orientation.signs 22 0x97b873b8b7818271754171b4b78171b4b274b78171b4b781b7415341b04143b885b475b471b443b1b781b451) = box27970_12_gram95_run0 :=
  box27970_12_gram95_run0_eq

private def box27970_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram95_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box27970_12_gram95_left : Option (Grid 12) := box27970_12_gram95_leftRows.map Grid.ofRows
private theorem box27970_12_gram95_left_eq : splitChild? row27970Orientation.signs box27970_12_gram95_run0 0 0 3 11 (-106214206428788) false = box27970_12_gram95_left := by decide +kernel

private def box27970_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram95_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box27970_12_gram95_right : Option (Grid 12) := box27970_12_gram95_rightRows.map Grid.ofRows
private theorem box27970_12_gram95_right_eq : splitChild? row27970Orientation.signs box27970_12_gram95_run0 0 0 3 11 (-106214206428788) true = box27970_12_gram95_right := by decide +kernel

private def box27970_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram95_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3a89385939683918352738463a2539053a143a7915341b0415041403152b063b997b873b843b85287a39563b481b498b395b385b391b3a14360b243b150b1b031))).map Grid.toRows)
private def box27970_12_gram96_run0 : Option (Grid 12) := box27970_12_gram96_run0Rows.map Grid.ofRows
private theorem box27970_12_gram96_run0_eq : (box27970_12_gram95_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3a89385939683918352738463a2539053a143a7915341b0415041403152b063b997b873b843b85287a39563b481b498b395b385b391b3a14360b243b150b1b031)) = box27970_12_gram96_run0 := by decide +kernel

private def box27970_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram96_run0.bind (run row27970Orientation.signs 18 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3))).map Grid.toRows)
private def box27970_12_gram96_run32 : Option (Grid 12) := box27970_12_gram96_run32Rows.map Grid.ofRows
private theorem box27970_12_gram96_run32_eq : (box27970_12_gram96_run0.bind (run row27970Orientation.signs 18 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3)) = box27970_12_gram96_run32 := by decide +kernel

private theorem box27970_12_gram96_run : box27970_12_gram95_left.bind (run row27970Orientation.signs 50 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3a89385939683918352738463a2539053a143a7915341b0415041403152b063b997b873b843b85287a39563b481b498b395b385b391b3a14360b243b150b1b031) = box27970_12_gram96_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3a89385939683918352738463a2539053a143a7915341b0415041403152b063b997b873b843b85287a39563b481b498b395b385b391b3a14360b243b150b1b031 box27970_12_gram96_run0_eq (box27970_12_gram96_run32_eq)

def box27970_12_gram96 : Tree 12 := .close 50 0x90a49083a062a281a871827194b02190925060b992b792a6a895a19581b480b495b385b3a89385939683918352738463a2539053a143a7915341b0415041403152b063b997b873b843b85287a39563b481b498b395b385b391b3a14360b243b150b1b031
private theorem box27970_12_gram96_checked : box27970_12_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram96_run (by decide +kernel)

private def box27970_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram95_right.bind (run row27970Orientation.signs 18 0x5287a895a39595b385b364b3a893a1935341403163b973b843b892b7a39598b397b391b3))).map Grid.toRows)
private def box27970_12_gram97_run0 : Option (Grid 12) := box27970_12_gram97_run0Rows.map Grid.ofRows
private theorem box27970_12_gram97_run0_eq : (box27970_12_gram95_right.bind (run row27970Orientation.signs 18 0x5287a895a39595b385b364b3a893a1935341403163b973b843b892b7a39598b397b391b3)) = box27970_12_gram97_run0 := by decide +kernel

private theorem box27970_12_gram97_run : box27970_12_gram95_right.bind (run row27970Orientation.signs 18 0x5287a895a39595b385b364b3a893a1935341403163b973b843b892b7a39598b397b391b3) = box27970_12_gram97_run0 :=
  box27970_12_gram97_run0_eq

private def box27970_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram97_run0 0 0 1 11 (102827631686452) false).map Grid.toRows)
private def box27970_12_gram97_left : Option (Grid 12) := box27970_12_gram97_leftRows.map Grid.ofRows
private theorem box27970_12_gram97_left_eq : splitChild? row27970Orientation.signs box27970_12_gram97_run0 0 0 1 11 (102827631686452) false = box27970_12_gram97_left := by decide +kernel

private def box27970_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram97_run0 0 0 1 11 (102827631686452) true).map Grid.toRows)
private def box27970_12_gram97_right : Option (Grid 12) := box27970_12_gram97_rightRows.map Grid.ofRows
private theorem box27970_12_gram97_right_eq : splitChild? row27970Orientation.signs box27970_12_gram97_run0 0 0 1 11 (102827631686452) true = box27970_12_gram97_right := by decide +kernel

private def box27970_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram97_left.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b391839083a25350b1b7818271b74175415341b04150418031403142b094b843b842b7528785b463b481b471b480b45273b05375b184b143b150b1b451b741b031))).map Grid.toRows)
private def box27970_12_gram98_run0 : Option (Grid 12) := box27970_12_gram98_run0Rows.map Grid.ofRows
private theorem box27970_12_gram98_run0_eq : (box27970_12_gram97_left.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b391839083a25350b1b7818271b74175415341b04150418031403142b094b843b842b7528785b463b481b471b480b45273b05375b184b143b150b1b451b741b031)) = box27970_12_gram98_run0 := by decide +kernel

private def box27970_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram98_run0.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b3))).map Grid.toRows)
private def box27970_12_gram98_run32 : Option (Grid 12) := box27970_12_gram98_run32Rows.map Grid.ofRows
private theorem box27970_12_gram98_run32_eq : (box27970_12_gram98_run0.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b3)) = box27970_12_gram98_run32 := by decide +kernel

private def box27970_12_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram98_run32.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4))).map Grid.toRows)
private def box27970_12_gram98_run64 : Option (Grid 12) := box27970_12_gram98_run64Rows.map Grid.ofRows
private theorem box27970_12_gram98_run64_eq : (box27970_12_gram98_run32.bind (run row27970Orientation.signs 32 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4)) = box27970_12_gram98_run64 := by decide +kernel

private def box27970_12_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram98_run64.bind (run row27970Orientation.signs 5 0xa2b6a295a574a7647632))).map Grid.toRows)
private def box27970_12_gram98_run96 : Option (Grid 12) := box27970_12_gram98_run96Rows.map Grid.ofRows
private theorem box27970_12_gram98_run96_eq : (box27970_12_gram98_run64.bind (run row27970Orientation.signs 5 0xa2b6a295a574a7647632)) = box27970_12_gram98_run96 := by decide +kernel

private theorem box27970_12_gram98_run : box27970_12_gram97_left.bind (run row27970Orientation.signs 101 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b391839083a25350b1b7818271b74175415341b04150418031403142b094b843b842b7528785b463b481b471b480b45273b05375b184b143b150b1b451b741b031) = box27970_12_gram98_run96 :=
  run_from_eq row27970Orientation.signs 32 69 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b391839083a25350b1b7818271b74175415341b04150418031403142b094b843b842b7528785b463b481b471b480b45273b05375b184b143b150b1b451b741b031 box27970_12_gram98_run0_eq (run_from_eq row27970Orientation.signs 32 37 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b3 box27970_12_gram98_run32_eq (run_from_eq row27970Orientation.signs 32 5 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4 box27970_12_gram98_run64_eq (box27970_12_gram98_run96_eq)))

def box27970_12_gram98 : Tree 12 := .close 101 0xa2b6a295a574a7647632b27192715290ba402130321032b997b873b864a852972197b2a692a5a29571b45273a062a891a791b7819271529021903270a8b997b873b892a632a571b470b4a184ba7490835273a2539253a053605360b2a062a891a791b7815290327063b960b997b873b8528792a6a39596b465b471b480b470b4a184b274705495b385b391839083a25350b1b7818271b74175415341b04150418031403142b094b843b842b7528785b463b481b471b480b45273b05375b184b143b150b1b451b741b031
private theorem box27970_12_gram98_checked : box27970_12_gram98.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram98_run (by decide +kernel)

private def box27970_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram97_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_12_gram99_run0 : Option (Grid 12) := box27970_12_gram99_run0Rows.map Grid.ofRows
private theorem box27970_12_gram99_run0_eq : (box27970_12_gram97_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_12_gram99_run0 := by decide +kernel

private theorem box27970_12_gram99_run : box27970_12_gram97_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_12_gram99_run0 :=
  box27970_12_gram99_run0_eq

def box27970_12_gram99 : Tree 12 := .close 1 0x41b5
private theorem box27970_12_gram99_checked : box27970_12_gram99.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram99_run (by decide +kernel)

def box27970_12_gram97 : Tree 12 := .split 18 0x5287a895a39595b385b364b3a893a1935341403163b973b843b892b7a39598b397b391b3 1 11 (102827631686452) box27970_12_gram98 box27970_12_gram99
private theorem box27970_12_gram97_checked : box27970_12_gram97.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram97_run box27970_12_gram97_left_eq box27970_12_gram97_right_eq box27970_12_gram98_checked box27970_12_gram99_checked

def box27970_12_gram95 : Tree 12 := .split 22 0x97b873b8b7818271754171b4b78171b4b274b78171b4b781b7415341b04143b885b475b471b443b1b781b451 3 11 (-106214206428788) box27970_12_gram96 box27970_12_gram97
private theorem box27970_12_gram95_checked : box27970_12_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram95_run box27970_12_gram95_left_eq box27970_12_gram95_right_eq box27970_12_gram96_checked box27970_12_gram97_checked

def box27970_12_gram85 : Tree 12 := .split 0 0x0 1 11 (91936278800453) box27970_12_gram86 box27970_12_gram95
theorem box27970_12_gram85_checked : box27970_12_gram85.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram85_run box27970_12_gram85_left_eq box27970_12_gram85_right_eq box27970_12_gram86_checked box27970_12_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
