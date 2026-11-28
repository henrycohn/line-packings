module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

/-! # Gram checks for row 27970 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram39_left.bind (run row27970Orientation.signs 4 0x437173b8b781b451))).map Grid.toRows)
private def box27970_5_gram40_run0 : Option (Grid 12) := box27970_5_gram40_run0Rows.map Grid.ofRows
private theorem box27970_5_gram40_run0_eq : (box27970_5_gram39_left.bind (run row27970Orientation.signs 4 0x437173b8b781b451)) = box27970_5_gram40_run0 := by decide +kernel

private theorem box27970_5_gram40_run : box27970_5_gram39_left.bind (run row27970Orientation.signs 4 0x437173b8b781b451) = box27970_5_gram40_run0 :=
  box27970_5_gram40_run0_eq

private def box27970_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram40_run0 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box27970_5_gram40_left : Option (Grid 12) := box27970_5_gram40_leftRows.map Grid.ofRows
private theorem box27970_5_gram40_left_eq : splitChild? row27970Orientation.signs box27970_5_gram40_run0 0 0 3 11 (-65738790323292) false = box27970_5_gram40_left := by decide +kernel

private def box27970_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram40_run0 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box27970_5_gram40_right : Option (Grid 12) := box27970_5_gram40_rightRows.map Grid.ofRows
private theorem box27970_5_gram40_right_eq : splitChild? row27970Orientation.signs box27970_5_gram40_run0 0 0 3 11 (-65738790323292) true = box27970_5_gram40_right := by decide +kernel

private def box27970_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram40_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_5_gram41_run0 : Option (Grid 12) := box27970_5_gram41_run0Rows.map Grid.ofRows
private theorem box27970_5_gram41_run0_eq : (box27970_5_gram40_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_5_gram41_run0 := by decide +kernel

private theorem box27970_5_gram41_run : box27970_5_gram40_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_5_gram41_run0 :=
  box27970_5_gram41_run0_eq

private def box27970_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram41_run0 0 0 1 11 (42361172280489) false).map Grid.toRows)
private def box27970_5_gram41_left : Option (Grid 12) := box27970_5_gram41_leftRows.map Grid.ofRows
private theorem box27970_5_gram41_left_eq : splitChild? row27970Orientation.signs box27970_5_gram41_run0 0 0 1 11 (42361172280489) false = box27970_5_gram41_left := by decide +kernel

private def box27970_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram41_run0 0 0 1 11 (42361172280489) true).map Grid.toRows)
private def box27970_5_gram41_right : Option (Grid 12) := box27970_5_gram41_rightRows.map Grid.ofRows
private theorem box27970_5_gram41_right_eq : splitChild? row27970Orientation.signs box27970_5_gram41_run0 0 0 1 11 (42361172280489) true = box27970_5_gram41_right := by decide +kernel

private def box27970_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram41_left.bind (run row27970Orientation.signs 5 0x91b843b773b1b781b451))).map Grid.toRows)
private def box27970_5_gram42_run0 : Option (Grid 12) := box27970_5_gram42_run0Rows.map Grid.ofRows
private theorem box27970_5_gram42_run0_eq : (box27970_5_gram41_left.bind (run row27970Orientation.signs 5 0x91b843b773b1b781b451)) = box27970_5_gram42_run0 := by decide +kernel

private theorem box27970_5_gram42_run : box27970_5_gram41_left.bind (run row27970Orientation.signs 5 0x91b843b773b1b781b451) = box27970_5_gram42_run0 :=
  box27970_5_gram42_run0_eq

private def box27970_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram42_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27970_5_gram42_left : Option (Grid 12) := box27970_5_gram42_leftRows.map Grid.ofRows
private theorem box27970_5_gram42_left_eq : splitChild? row27970Orientation.signs box27970_5_gram42_run0 0 0 3 11 (-89116408366095) false = box27970_5_gram42_left := by decide +kernel

private def box27970_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram42_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27970_5_gram42_right : Option (Grid 12) := box27970_5_gram42_rightRows.map Grid.ofRows
private theorem box27970_5_gram42_right_eq : splitChild? row27970Orientation.signs box27970_5_gram42_run0 0 0 3 11 (-89116408366095) true = box27970_5_gram42_right := by decide +kernel

private def box27970_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram42_left.bind (run row27970Orientation.signs 32 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b063b961b39683607263b1768161b063b99683607263b1768161b06072768161b0607280b170b1b781768161b843b78193b78161b063b998b391b381b373b1b031))).map Grid.toRows)
private def box27970_5_gram43_run0 : Option (Grid 12) := box27970_5_gram43_run0Rows.map Grid.ofRows
private theorem box27970_5_gram43_run0_eq : (box27970_5_gram42_left.bind (run row27970Orientation.signs 32 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b063b961b39683607263b1768161b063b99683607263b1768161b06072768161b0607280b170b1b781768161b843b78193b78161b063b998b391b381b373b1b031)) = box27970_5_gram43_run0 := by decide +kernel

private def box27970_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram43_run0.bind (run row27970Orientation.signs 22 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b0))).map Grid.toRows)
private def box27970_5_gram43_run32 : Option (Grid 12) := box27970_5_gram43_run32Rows.map Grid.ofRows
private theorem box27970_5_gram43_run32_eq : (box27970_5_gram43_run0.bind (run row27970Orientation.signs 22 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b0)) = box27970_5_gram43_run32 := by decide +kernel

private theorem box27970_5_gram43_run : box27970_5_gram42_left.bind (run row27970Orientation.signs 54 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b063b961b39683607263b1768161b063b99683607263b1768161b06072768161b0607280b170b1b781768161b843b78193b78161b063b998b391b381b373b1b031) = box27970_5_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 22 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b063b961b39683607263b1768161b063b99683607263b1768161b06072768161b0607280b170b1b781768161b843b78193b78161b063b998b391b381b373b1b031 box27970_5_gram43_run0_eq (box27970_5_gram43_run32_eq)

def box27970_5_gram43 : Tree 12 := .close 54 0x64a3645363b16180643063b965b396838063607263b17681603161b063b961b39683607263b143b1768161b063b961b39683607263b1768161b063b99683607263b1768161b06072768161b0607280b170b1b781768161b843b78193b78161b063b998b391b381b373b1b031
private theorem box27970_5_gram43_checked : box27970_5_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram43_run (by decide +kernel)

private def box27970_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram42_right.bind (run row27970Orientation.signs 32 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43607243b1b78176818271218071b470b480b1b781827121b0b21061b871b48193b45343b1b781b271405161b021b0b21071b498b391b381b3b45343b150b1b031))).map Grid.toRows)
private def box27970_5_gram44_run0 : Option (Grid 12) := box27970_5_gram44_run0Rows.map Grid.ofRows
private theorem box27970_5_gram44_run0_eq : (box27970_5_gram42_right.bind (run row27970Orientation.signs 32 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43607243b1b78176818271218071b470b480b1b781827121b0b21061b871b48193b45343b1b781b271405161b021b0b21071b498b391b381b3b45343b150b1b031)) = box27970_5_gram44_run0 := by decide +kernel

private def box27970_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram44_run0.bind (run row27970Orientation.signs 31 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43))).map Grid.toRows)
private def box27970_5_gram44_run32 : Option (Grid 12) := box27970_5_gram44_run32Rows.map Grid.ofRows
private theorem box27970_5_gram44_run32_eq : (box27970_5_gram44_run0.bind (run row27970Orientation.signs 31 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43)) = box27970_5_gram44_run32 := by decide +kernel

private theorem box27970_5_gram44_run : box27970_5_gram42_right.bind (run row27970Orientation.signs 63 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43607243b1b78176818271218071b470b480b1b781827121b0b21061b871b48193b45343b1b781b271405161b021b0b21071b498b391b381b3b45343b150b1b031) = box27970_5_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43607243b1b78176818271218071b470b480b1b781827121b0b21061b871b48193b45343b1b781b271405161b021b0b21071b498b391b381b3b45343b150b1b031 box27970_5_gram44_run0_eq (box27970_5_gram44_run32_eq)

def box27970_5_gram44 : Tree 12 := .close 63 0x86a0a860a820a2b6a0b6a043608260727681a0818271ba412180b210a18661826172827161b02180a8b971b4607276b1b7817681827161b0218071b4ba43607243b1b78176818271218071b470b480b1b781827121b0b21061b871b48193b45343b1b781b271405161b021b0b21071b498b391b381b3b45343b150b1b031
private theorem box27970_5_gram44_checked : box27970_5_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram44_run (by decide +kernel)

def box27970_5_gram42 : Tree 12 := .split 5 0x91b843b773b1b781b451 3 11 (-89116408366095) box27970_5_gram43 box27970_5_gram44
private theorem box27970_5_gram42_checked : box27970_5_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram42_run box27970_5_gram42_left_eq box27970_5_gram42_right_eq box27970_5_gram43_checked box27970_5_gram44_checked

private def box27970_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram41_right.bind (run row27970Orientation.signs 7 0x75b461b4b274b04343b1b781b451))).map Grid.toRows)
private def box27970_5_gram45_run0 : Option (Grid 12) := box27970_5_gram45_run0Rows.map Grid.ofRows
private theorem box27970_5_gram45_run0_eq : (box27970_5_gram41_right.bind (run row27970Orientation.signs 7 0x75b461b4b274b04343b1b781b451)) = box27970_5_gram45_run0 := by decide +kernel

private theorem box27970_5_gram45_run : box27970_5_gram41_right.bind (run row27970Orientation.signs 7 0x75b461b4b274b04343b1b781b451) = box27970_5_gram45_run0 :=
  box27970_5_gram45_run0_eq

private def box27970_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram45_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27970_5_gram45_left : Option (Grid 12) := box27970_5_gram45_leftRows.map Grid.ofRows
private theorem box27970_5_gram45_left_eq : splitChild? row27970Orientation.signs box27970_5_gram45_run0 0 0 3 11 (-89116408366095) false = box27970_5_gram45_left := by decide +kernel

private def box27970_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram45_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27970_5_gram45_right : Option (Grid 12) := box27970_5_gram45_rightRows.map Grid.ofRows
private theorem box27970_5_gram45_right_eq : splitChild? row27970Orientation.signs box27970_5_gram45_run0 0 0 3 11 (-89116408366095) true = box27970_5_gram45_right := by decide +kernel

private def box27970_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram45_left.bind (run row27970Orientation.signs 32 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b781768161b071b4607276b173b170b1b78171b4b78161b871b48193b78171b491b3ba43a043b78163b973b891b8a395a09596b498b394b381b353b143b150b140b1b031))).map Grid.toRows)
private def box27970_5_gram46_run0 : Option (Grid 12) := box27970_5_gram46_run0Rows.map Grid.ofRows
private theorem box27970_5_gram46_run0_eq : (box27970_5_gram45_left.bind (run row27970Orientation.signs 32 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b781768161b071b4607276b173b170b1b78171b4b78161b871b48193b78171b491b3ba43a043b78163b973b891b8a395a09596b498b394b381b353b143b150b140b1b031)) = box27970_5_gram46_run0 := by decide +kernel

private def box27970_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram46_run0.bind (run row27970Orientation.signs 16 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b7817681))).map Grid.toRows)
private def box27970_5_gram46_run32 : Option (Grid 12) := box27970_5_gram46_run32Rows.map Grid.ofRows
private theorem box27970_5_gram46_run32_eq : (box27970_5_gram46_run0.bind (run row27970Orientation.signs 16 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b7817681)) = box27970_5_gram46_run32 := by decide +kernel

private theorem box27970_5_gram46_run : box27970_5_gram45_left.bind (run row27970Orientation.signs 48 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b781768161b071b4607276b173b170b1b78171b4b78161b871b48193b78171b491b3ba43a043b78163b973b891b8a395a09596b498b394b381b353b143b150b140b1b031) = box27970_5_gram46_run32 :=
  run_from_eq row27970Orientation.signs 32 16 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b781768161b071b4607276b173b170b1b78171b4b78161b871b48193b78171b491b3ba43a043b78163b973b891b8a395a09596b498b394b381b353b143b150b140b1b031 box27970_5_gram46_run0_eq (box27970_5_gram46_run32_eq)

def box27970_5_gram46 : Tree 12 := .close 48 0x654161b065a064a0643063b960a950a9a0b696836372607276b170b1b781768161b071b4607276b173b170b1b78171b4b78161b871b48193b78171b491b3ba43a043b78163b973b891b8a395a09596b498b394b381b353b143b150b140b1b031
private theorem box27970_5_gram46_checked : box27970_5_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram46_run (by decide +kernel)

private def box27970_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram45_right.bind (run row27970Orientation.signs 32 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9a2b632a571b452a38193ba4375b1b78152713210a3b9a2b6a09571b491b3a093ba4375b1b781405121b0b2105210a3b991b898b381b3ba4353b143b150b1b031))).map Grid.toRows)
private def box27970_5_gram47_run0 : Option (Grid 12) := box27970_5_gram47_run0Rows.map Grid.ofRows
private theorem box27970_5_gram47_run0_eq : (box27970_5_gram45_right.bind (run row27970Orientation.signs 32 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9a2b632a571b452a38193ba4375b1b78152713210a3b9a2b6a09571b491b3a093ba4375b1b781405121b0b2105210a3b991b898b381b3ba4353b143b150b1b031)) = box27970_5_gram47_run0 := by decide +kernel

private def box27970_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram47_run0.bind (run row27970Orientation.signs 30 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9))).map Grid.toRows)
private def box27970_5_gram47_run32 : Option (Grid 12) := box27970_5_gram47_run32Rows.map Grid.ofRows
private theorem box27970_5_gram47_run32_eq : (box27970_5_gram47_run0.bind (run row27970Orientation.signs 30 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9)) = box27970_5_gram47_run32 := by decide +kernel

private theorem box27970_5_gram47_run : box27970_5_gram45_right.bind (run row27970Orientation.signs 62 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9a2b632a571b452a38193ba4375b1b78152713210a3b9a2b6a09571b491b3a093ba4375b1b781405121b0b2105210a3b991b898b381b3ba4353b143b150b1b031) = box27970_5_gram47_run32 :=
  run_from_eq row27970Orientation.signs 32 30 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9a2b632a571b452a38193ba4375b1b78152713210a3b9a2b6a09571b491b3a093ba4375b1b781405121b0b2105210a3b991b898b381b3ba4353b143b150b1b031 box27970_5_gram47_run0_eq (box27970_5_gram47_run32_eq)

def box27970_5_gram47 : Tree 12 := .close 62 0xa08380a2a082a072a84242b170b1a781a2818271b251425121303210a8b9a3b9a2b6b2a632a571b452a3a253ba43a04384b180b1b78152712130a3b9a2b632a571b452a38193ba4375b1b78152713210a3b9a2b6a09571b491b3a093ba4375b1b781405121b0b2105210a3b991b898b381b3ba4353b143b150b1b031
private theorem box27970_5_gram47_checked : box27970_5_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram47_run (by decide +kernel)

def box27970_5_gram45 : Tree 12 := .split 7 0x75b461b4b274b04343b1b781b451 3 11 (-89116408366095) box27970_5_gram46 box27970_5_gram47
private theorem box27970_5_gram45_checked : box27970_5_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram45_run box27970_5_gram45_left_eq box27970_5_gram45_right_eq box27970_5_gram46_checked box27970_5_gram47_checked

def box27970_5_gram41 : Tree 12 := .split 1 0x98b3 1 11 (42361172280489) box27970_5_gram42 box27970_5_gram45
private theorem box27970_5_gram41_checked : box27970_5_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram41_run box27970_5_gram41_left_eq box27970_5_gram41_right_eq box27970_5_gram42_checked box27970_5_gram45_checked

private def box27970_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram40_right.bind (run row27970Orientation.signs 32 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1b781a781a0812180b2105210a8b9a3b9b398a2b698b382b380b38193b453ba43a143b043504343b1b210b39898b391b3b45343b14371b03191b8b39898b373b1))).map Grid.toRows)
private def box27970_5_gram48_run0 : Option (Grid 12) := box27970_5_gram48_run0Rows.map Grid.ofRows
private theorem box27970_5_gram48_run0_eq : (box27970_5_gram40_right.bind (run row27970Orientation.signs 32 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1b781a781a0812180b2105210a8b9a3b9b398a2b698b382b380b38193b453ba43a143b043504343b1b210b39898b391b3b45343b14371b03191b8b39898b373b1)) = box27970_5_gram48_run0 := by decide +kernel

private def box27970_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram48_run0.bind (run row27970Orientation.signs 19 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1))).map Grid.toRows)
private def box27970_5_gram48_run32 : Option (Grid 12) := box27970_5_gram48_run32Rows.map Grid.ofRows
private theorem box27970_5_gram48_run32_eq : (box27970_5_gram48_run0.bind (run row27970Orientation.signs 19 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1)) = box27970_5_gram48_run32 := by decide +kernel

private theorem box27970_5_gram48_run : box27970_5_gram40_right.bind (run row27970Orientation.signs 51 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1b781a781a0812180b2105210a8b9a3b9b398a2b698b382b380b38193b453ba43a143b043504343b1b210b39898b391b3b45343b14371b03191b8b39898b373b1) = box27970_5_gram48_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1b781a781a0812180b2105210a8b9a3b9b398a2b698b382b380b38193b453ba43a143b043504343b1b210b39898b391b3b45343b14371b03191b8b39898b373b1 box27970_5_gram48_run0_eq (box27970_5_gram48_run32_eq)

def box27970_5_gram48 : Tree 12 := .close 51 0x205452a342a3a283827182a021303210a8b9a3b9a2b632a571b452a3ba43a043a07243b170b1b781a781a0812180b2105210a8b9a3b9b398a2b698b382b380b38193b453ba43a143b043504343b1b210b39898b391b3b45343b14371b03191b8b39898b373b1
private theorem box27970_5_gram48_checked : box27970_5_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram48_run (by decide +kernel)

def box27970_5_gram40 : Tree 12 := .split 4 0x437173b8b781b451 3 11 (-65738790323292) box27970_5_gram41 box27970_5_gram48
theorem box27970_5_gram40_checked : box27970_5_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram40_run box27970_5_gram40_left_eq box27970_5_gram40_right_eq box27970_5_gram41_checked box27970_5_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
