module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.Bounds

/-! # Gram checks for row 30502 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520))).map Grid.toRows)
private def box30502_15_gram10_run0 : Option (Grid 12) := box30502_15_gram10_run0Rows.map Grid.ofRows
private theorem box30502_15_gram10_run0_eq : (box30502_15_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520)) = box30502_15_gram10_run0 := by decide +kernel

private theorem box30502_15_gram10_run : box30502_15_gram9_left.bind (run row30502Orientation.signs 6 0x812081528560605221508520) = box30502_15_gram10_run0 :=
  box30502_15_gram10_run0_eq

private def box30502_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_run0 0 0 2 3 (92944708016892) false).map Grid.toRows)
private def box30502_15_gram10_left : Option (Grid 12) := box30502_15_gram10_leftRows.map Grid.ofRows
private theorem box30502_15_gram10_left_eq : splitChild? row30502Orientation.signs box30502_15_gram10_run0 0 0 2 3 (92944708016892) false = box30502_15_gram10_left := by decide +kernel

private def box30502_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_run0 0 0 2 3 (92944708016892) true).map Grid.toRows)
private def box30502_15_gram10_right : Option (Grid 12) := box30502_15_gram10_rightRows.map Grid.ofRows
private theorem box30502_15_gram10_right_eq : splitChild? row30502Orientation.signs box30502_15_gram10_run0 0 0 2 3 (92944708016892) true = box30502_15_gram10_right := by decide +kernel

private theorem box30502_15_gram11_run : box30502_15_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram10_left

private def box30502_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_left 0 0 0 5 (152808028857206) false).map Grid.toRows)
private def box30502_15_gram11_left : Option (Grid 12) := box30502_15_gram11_leftRows.map Grid.ofRows
private theorem box30502_15_gram11_left_eq : splitChild? row30502Orientation.signs box30502_15_gram10_left 0 0 0 5 (152808028857206) false = box30502_15_gram11_left := by decide +kernel

private def box30502_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_left 0 0 0 5 (152808028857206) true).map Grid.toRows)
private def box30502_15_gram11_right : Option (Grid 12) := box30502_15_gram11_rightRows.map Grid.ofRows
private theorem box30502_15_gram11_right_eq : splitChild? row30502Orientation.signs box30502_15_gram10_left 0 0 0 5 (152808028857206) true = box30502_15_gram11_right := by decide +kernel

private def box30502_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram11_left.bind (run row30502Orientation.signs 32 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032b32032b8b32032b8b265b682b0828260b32032b8b26580b2b682b082b32032b8b265b682b680b320b082b0518260b086b685b065b18280626052856081602150))).map Grid.toRows)
private def box30502_15_gram12_run0 : Option (Grid 12) := box30502_15_gram12_run0Rows.map Grid.ofRows
private theorem box30502_15_gram12_run0_eq : (box30502_15_gram11_left.bind (run row30502Orientation.signs 32 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032b32032b8b32032b8b265b682b0828260b32032b8b26580b2b682b082b32032b8b265b682b680b320b082b0518260b086b685b065b18280626052856081602150)) = box30502_15_gram12_run0 := by decide +kernel

private def box30502_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram12_run0.bind (run row30502Orientation.signs 20 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032))).map Grid.toRows)
private def box30502_15_gram12_run32 : Option (Grid 12) := box30502_15_gram12_run32Rows.map Grid.ofRows
private theorem box30502_15_gram12_run32_eq : (box30502_15_gram12_run0.bind (run row30502Orientation.signs 20 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032)) = box30502_15_gram12_run32 := by decide +kernel

private theorem box30502_15_gram12_run : box30502_15_gram11_left.bind (run row30502Orientation.signs 52 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032b32032b8b32032b8b265b682b0828260b32032b8b26580b2b682b082b32032b8b265b682b680b320b082b0518260b086b685b065b18280626052856081602150) = box30502_15_gram12_run32 :=
  run_from_eq row30502Orientation.signs 32 20 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032b32032b8b32032b8b265b682b0828260b32032b8b26580b2b682b082b32032b8b265b682b680b320b082b0518260b086b685b065b18280626052856081602150 box30502_15_gram12_run0_eq (box30502_15_gram12_run32_eq)

def box30502_15_gram12 : Tree 12 := .close 52 0xb073b382b08280327032b2808260b720b32032b8b265b08280327032b6808260b32032b8b0828032b32032b8b32032b8b265b682b0828260b32032b8b26580b2b682b082b32032b8b265b682b680b320b082b0518260b086b685b065b18280626052856081602150
private theorem box30502_15_gram12_checked : box30502_15_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram12_run (by decide +kernel)

private def box30502_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram11_right.bind (run row30502Orientation.signs 15 0xb680b051b160b051b680b182b0826152b051216081b2b182605281602150))).map Grid.toRows)
private def box30502_15_gram13_run0 : Option (Grid 12) := box30502_15_gram13_run0Rows.map Grid.ofRows
private theorem box30502_15_gram13_run0_eq : (box30502_15_gram11_right.bind (run row30502Orientation.signs 15 0xb680b051b160b051b680b182b0826152b051216081b2b182605281602150)) = box30502_15_gram13_run0 := by decide +kernel

private theorem box30502_15_gram13_run : box30502_15_gram11_right.bind (run row30502Orientation.signs 15 0xb680b051b160b051b680b182b0826152b051216081b2b182605281602150) = box30502_15_gram13_run0 :=
  box30502_15_gram13_run0_eq

private def box30502_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram13_run0 0 0 2 3 (82433318673010) false).map Grid.toRows)
private def box30502_15_gram13_left : Option (Grid 12) := box30502_15_gram13_leftRows.map Grid.ofRows
private theorem box30502_15_gram13_left_eq : splitChild? row30502Orientation.signs box30502_15_gram13_run0 0 0 2 3 (82433318673010) false = box30502_15_gram13_left := by decide +kernel

private def box30502_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram13_run0 0 0 2 3 (82433318673010) true).map Grid.toRows)
private def box30502_15_gram13_right : Option (Grid 12) := box30502_15_gram13_rightRows.map Grid.ofRows
private theorem box30502_15_gram13_right_eq : splitChild? row30502Orientation.signs box30502_15_gram13_run0 0 0 2 3 (82433318673010) true = box30502_15_gram13_right := by decide +kernel

private def box30502_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram13_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_15_gram14_run0 : Option (Grid 12) := box30502_15_gram14_run0Rows.map Grid.ofRows
private theorem box30502_15_gram14_run0_eq : (box30502_15_gram13_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_15_gram14_run0 := by decide +kernel

private theorem box30502_15_gram14_run : box30502_15_gram13_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_15_gram14_run0 :=
  box30502_15_gram14_run0_eq

private def box30502_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram14_run0 0 0 0 5 (162289833655911) false).map Grid.toRows)
private def box30502_15_gram14_left : Option (Grid 12) := box30502_15_gram14_leftRows.map Grid.ofRows
private theorem box30502_15_gram14_left_eq : splitChild? row30502Orientation.signs box30502_15_gram14_run0 0 0 0 5 (162289833655911) false = box30502_15_gram14_left := by decide +kernel

private def box30502_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram14_run0 0 0 0 5 (162289833655911) true).map Grid.toRows)
private def box30502_15_gram14_right : Option (Grid 12) := box30502_15_gram14_rightRows.map Grid.ofRows
private theorem box30502_15_gram14_right_eq : splitChild? row30502Orientation.signs box30502_15_gram14_run0 0 0 0 5 (162289833655911) true = box30502_15_gram14_right := by decide +kernel

private def box30502_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram14_left.bind (run row30502Orientation.signs 26 0xb83232b0b230b32032b882b3b283b073b753b382b051b7608260b1607620b320b386b26563526052b051b621b160615021505320))).map Grid.toRows)
private def box30502_15_gram15_run0 : Option (Grid 12) := box30502_15_gram15_run0Rows.map Grid.ofRows
private theorem box30502_15_gram15_run0_eq : (box30502_15_gram14_left.bind (run row30502Orientation.signs 26 0xb83232b0b230b32032b882b3b283b073b753b382b051b7608260b1607620b320b386b26563526052b051b621b160615021505320)) = box30502_15_gram15_run0 := by decide +kernel

private theorem box30502_15_gram15_run : box30502_15_gram14_left.bind (run row30502Orientation.signs 26 0xb83232b0b230b32032b882b3b283b073b753b382b051b7608260b1607620b320b386b26563526052b051b621b160615021505320) = box30502_15_gram15_run0 :=
  box30502_15_gram15_run0_eq

def box30502_15_gram15 : Tree 12 := .close 26 0xb83232b0b230b32032b882b3b283b073b753b382b051b7608260b1607620b320b386b26563526052b051b621b160615021505320
private theorem box30502_15_gram15_checked : box30502_15_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram15_run (by decide +kernel)

private def box30502_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram14_right.bind (run row30502Orientation.signs 32 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283b07380739863b753b453b153b38287328761b0515431b621b760b1608160716061507620b320632031205497b9864375b265b06563526052b650215075205320))).map Grid.toRows)
private def box30502_15_gram16_run0 : Option (Grid 12) := box30502_15_gram16_run0Rows.map Grid.ofRows
private theorem box30502_15_gram16_run0_eq : (box30502_15_gram14_right.bind (run row30502Orientation.signs 32 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283b07380739863b753b453b153b38287328761b0515431b621b760b1608160716061507620b320632031205497b9864375b265b06563526052b650215075205320)) = box30502_15_gram16_run0 := by decide +kernel

private def box30502_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram16_run0.bind (run row30502Orientation.signs 28 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283))).map Grid.toRows)
private def box30502_15_gram16_run32 : Option (Grid 12) := box30502_15_gram16_run32Rows.map Grid.ofRows
private theorem box30502_15_gram16_run32_eq : (box30502_15_gram16_run0.bind (run row30502Orientation.signs 28 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283)) = box30502_15_gram16_run32 := by decide +kernel

private theorem box30502_15_gram16_run : box30502_15_gram14_right.bind (run row30502Orientation.signs 60 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283b07380739863b753b453b153b38287328761b0515431b621b760b1608160716061507620b320632031205497b9864375b265b06563526052b650215075205320) = box30502_15_gram16_run32 :=
  run_from_eq row30502Orientation.signs 32 28 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283b07380739863b753b453b153b38287328761b0515431b621b760b1608160716061507620b320632031205497b9864375b265b06563526052b650215075205320 box30502_15_gram16_run0_eq (box30502_15_gram16_run32_eq)

def box30502_15_gram16 : Tree 12 := .close 60 0x319661757194917474bab497918631b574a5a5b39863b953975381b2b382b7325471b761b680b32074ba63b8a3b79586a375617582b3b283b07380739863b753b453b153b38287328761b0515431b621b760b1608160716061507620b320632031205497b9864375b265b06563526052b650215075205320
private theorem box30502_15_gram16_checked : box30502_15_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box30502_15_gram16_run (by decide +kernel)

def box30502_15_gram14 : Tree 12 := .split 1 0x7032 0 5 (162289833655911) box30502_15_gram15 box30502_15_gram16
private theorem box30502_15_gram14_checked : box30502_15_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram14_run box30502_15_gram14_left_eq box30502_15_gram14_right_eq box30502_15_gram15_checked box30502_15_gram16_checked

private def box30502_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram13_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_15_gram17_run0 : Option (Grid 12) := box30502_15_gram17_run0Rows.map Grid.ofRows
private theorem box30502_15_gram17_run0_eq : (box30502_15_gram13_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_15_gram17_run0 := by decide +kernel

private theorem box30502_15_gram17_run : box30502_15_gram13_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_15_gram17_run0 :=
  box30502_15_gram17_run0_eq

private def box30502_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram17_run0 0 0 0 5 (162289833655911) false).map Grid.toRows)
private def box30502_15_gram17_left : Option (Grid 12) := box30502_15_gram17_leftRows.map Grid.ofRows
private theorem box30502_15_gram17_left_eq : splitChild? row30502Orientation.signs box30502_15_gram17_run0 0 0 0 5 (162289833655911) false = box30502_15_gram17_left := by decide +kernel

private def box30502_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram17_run0 0 0 0 5 (162289833655911) true).map Grid.toRows)
private def box30502_15_gram17_right : Option (Grid 12) := box30502_15_gram17_rightRows.map Grid.ofRows
private theorem box30502_15_gram17_right_eq : splitChild? row30502Orientation.signs box30502_15_gram17_run0 0 0 0 5 (162289833655911) true = box30502_15_gram17_right := by decide +kernel

private def box30502_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram17_left.bind (run row30502Orientation.signs 32 0xb083b0738073b75380b2b382b0828732803270328761b051b3205320712032b8b38681b5b265b68085608260b1607160b65061507620b320b26563526052b051b62121505320))).map Grid.toRows)
private def box30502_15_gram18_run0 : Option (Grid 12) := box30502_15_gram18_run0Rows.map Grid.ofRows
private theorem box30502_15_gram18_run0_eq : (box30502_15_gram17_left.bind (run row30502Orientation.signs 32 0xb083b0738073b75380b2b382b0828732803270328761b051b3205320712032b8b38681b5b265b68085608260b1607160b65061507620b320b26563526052b051b62121505320)) = box30502_15_gram18_run0 := by decide +kernel

private def box30502_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram18_run0.bind (run row30502Orientation.signs 3 0xb083b0738073))).map Grid.toRows)
private def box30502_15_gram18_run32 : Option (Grid 12) := box30502_15_gram18_run32Rows.map Grid.ofRows
private theorem box30502_15_gram18_run32_eq : (box30502_15_gram18_run0.bind (run row30502Orientation.signs 3 0xb083b0738073)) = box30502_15_gram18_run32 := by decide +kernel

private theorem box30502_15_gram18_run : box30502_15_gram17_left.bind (run row30502Orientation.signs 35 0xb083b0738073b75380b2b382b0828732803270328761b051b3205320712032b8b38681b5b265b68085608260b1607160b65061507620b320b26563526052b051b62121505320) = box30502_15_gram18_run32 :=
  run_from_eq row30502Orientation.signs 32 3 0xb083b0738073b75380b2b382b0828732803270328761b051b3205320712032b8b38681b5b265b68085608260b1607160b65061507620b320b26563526052b051b62121505320 box30502_15_gram18_run0_eq (box30502_15_gram18_run32_eq)

def box30502_15_gram18 : Tree 12 := .close 35 0xb083b0738073b75380b2b382b0828732803270328761b051b3205320712032b8b38681b5b265b68085608260b1607160b65061507620b320b26563526052b051b62121505320
private theorem box30502_15_gram18_checked : box30502_15_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram18_run (by decide +kernel)

private def box30502_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram17_right.bind (run row30502Orientation.signs 32 0xb083807380b2b3828732b0327032b051b230b32032b887b382b3b283b753b153b382b051b1606150b3203120b365b265b06563526052b051b621b160b6506150215075205320))).map Grid.toRows)
private def box30502_15_gram19_run0 : Option (Grid 12) := box30502_15_gram19_run0Rows.map Grid.ofRows
private theorem box30502_15_gram19_run0_eq : (box30502_15_gram17_right.bind (run row30502Orientation.signs 32 0xb083807380b2b3828732b0327032b051b230b32032b887b382b3b283b753b153b382b051b1606150b3203120b365b265b06563526052b051b621b160b6506150215075205320)) = box30502_15_gram19_run0 := by decide +kernel

private def box30502_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram19_run0.bind (run row30502Orientation.signs 3 0xb083807380b2))).map Grid.toRows)
private def box30502_15_gram19_run32 : Option (Grid 12) := box30502_15_gram19_run32Rows.map Grid.ofRows
private theorem box30502_15_gram19_run32_eq : (box30502_15_gram19_run0.bind (run row30502Orientation.signs 3 0xb083807380b2)) = box30502_15_gram19_run32 := by decide +kernel

private theorem box30502_15_gram19_run : box30502_15_gram17_right.bind (run row30502Orientation.signs 35 0xb083807380b2b3828732b0327032b051b230b32032b887b382b3b283b753b153b382b051b1606150b3203120b365b265b06563526052b051b621b160b6506150215075205320) = box30502_15_gram19_run32 :=
  run_from_eq row30502Orientation.signs 32 3 0xb083807380b2b3828732b0327032b051b230b32032b887b382b3b283b753b153b382b051b1606150b3203120b365b265b06563526052b051b621b160b6506150215075205320 box30502_15_gram19_run0_eq (box30502_15_gram19_run32_eq)

def box30502_15_gram19 : Tree 12 := .close 35 0xb083807380b2b3828732b0327032b051b230b32032b887b382b3b283b753b153b382b051b1606150b3203120b365b265b06563526052b051b621b160b6506150215075205320
private theorem box30502_15_gram19_checked : box30502_15_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30502_15_gram19_run (by decide +kernel)

def box30502_15_gram17 : Tree 12 := .split 1 0x7032 0 5 (162289833655911) box30502_15_gram18 box30502_15_gram19
private theorem box30502_15_gram17_checked : box30502_15_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram17_run box30502_15_gram17_left_eq box30502_15_gram17_right_eq box30502_15_gram18_checked box30502_15_gram19_checked

def box30502_15_gram13 : Tree 12 := .split 15 0xb680b051b160b051b680b182b0826152b051216081b2b182605281602150 2 3 (82433318673010) box30502_15_gram14 box30502_15_gram17
private theorem box30502_15_gram13_checked : box30502_15_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram13_run box30502_15_gram13_left_eq box30502_15_gram13_right_eq box30502_15_gram14_checked box30502_15_gram17_checked

def box30502_15_gram11 : Tree 12 := .split 0 0x0 0 5 (152808028857206) box30502_15_gram12 box30502_15_gram13
private theorem box30502_15_gram11_checked : box30502_15_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram11_run box30502_15_gram11_left_eq box30502_15_gram11_right_eq box30502_15_gram12_checked box30502_15_gram13_checked

private theorem box30502_15_gram20_run : box30502_15_gram10_right.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram10_right :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram10_right

private def box30502_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_right 0 0 0 5 (152808028857206) false).map Grid.toRows)
private def box30502_15_gram20_left : Option (Grid 12) := box30502_15_gram20_leftRows.map Grid.ofRows
private theorem box30502_15_gram20_left_eq : splitChild? row30502Orientation.signs box30502_15_gram10_right 0 0 0 5 (152808028857206) false = box30502_15_gram20_left := by decide +kernel

private def box30502_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram10_right 0 0 0 5 (152808028857206) true).map Grid.toRows)
private def box30502_15_gram20_right : Option (Grid 12) := box30502_15_gram20_rightRows.map Grid.ofRows
private theorem box30502_15_gram20_right_eq : splitChild? row30502Orientation.signs box30502_15_gram10_right 0 0 0 5 (152808028857206) true = box30502_15_gram20_right := by decide +kernel

private def box30502_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram20_left.bind (run row30502Orientation.signs 32 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680b280856082608160b32080939863b0826381312081b59052b051856082608160216061506320b986b0866395b685b0659253b182806260528560816021505320))).map Grid.toRows)
private def box30502_15_gram21_run0 : Option (Grid 12) := box30502_15_gram21_run0Rows.map Grid.ofRows
private theorem box30502_15_gram21_run0_eq : (box30502_15_gram20_left.bind (run row30502Orientation.signs 32 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680b280856082608160b32080939863b0826381312081b59052b051856082608160216061506320b986b0866395b685b0659253b182806260528560816021505320)) = box30502_15_gram21_run0 := by decide +kernel

private def box30502_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram21_run0.bind (run row30502Orientation.signs 32 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680))).map Grid.toRows)
private def box30502_15_gram21_run32 : Option (Grid 12) := box30502_15_gram21_run32Rows.map Grid.ofRows
private theorem box30502_15_gram21_run32_eq : (box30502_15_gram21_run0.bind (run row30502Orientation.signs 32 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680)) = box30502_15_gram21_run32 := by decide +kernel

private def box30502_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram21_run32.bind (run row30502Orientation.signs 1 0xb230))).map Grid.toRows)
private def box30502_15_gram21_run64 : Option (Grid 12) := box30502_15_gram21_run64Rows.map Grid.ofRows
private theorem box30502_15_gram21_run64_eq : (box30502_15_gram21_run32.bind (run row30502Orientation.signs 1 0xb230)) = box30502_15_gram21_run64 := by decide +kernel

private theorem box30502_15_gram21_run : box30502_15_gram20_left.bind (run row30502Orientation.signs 65 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680b280856082608160b32080939863b0826381312081b59052b051856082608160216061506320b986b0866395b685b0659253b182806260528560816021505320) = box30502_15_gram21_run64 :=
  run_from_eq row30502Orientation.signs 32 33 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680b280856082608160b32080939863b0826381312081b59052b051856082608160216061506320b986b0866395b685b0659253b182806260528560816021505320 box30502_15_gram21_run0_eq (run_from_eq row30502Orientation.signs 32 1 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680 box30502_15_gram21_run32_eq (box30502_15_gram21_run64_eq))

def box30502_15_gram21 : Tree 12 := .close 65 0xb23032b8b38282b0b280b32032b8809390b2b392b982b08282b0b28092b6809398639052b93263818160b32092b681b5b26580939863b982b682b082b9326381b680b280856082608160b32080939863b0826381312081b59052b051856082608160216061506320b986b0866395b685b0659253b182806260528560816021505320
private theorem box30502_15_gram21_checked : box30502_15_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram21_run (by decide +kernel)

private def box30502_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram20_right.bind (run row30502Orientation.signs 21 0xb680b320b051b160b680b986b6859863b08261529052b051216054979253b18263526052816021505320))).map Grid.toRows)
private def box30502_15_gram22_run0 : Option (Grid 12) := box30502_15_gram22_run0Rows.map Grid.ofRows
private theorem box30502_15_gram22_run0_eq : (box30502_15_gram20_right.bind (run row30502Orientation.signs 21 0xb680b320b051b160b680b986b6859863b08261529052b051216054979253b18263526052816021505320)) = box30502_15_gram22_run0 := by decide +kernel

private theorem box30502_15_gram22_run : box30502_15_gram20_right.bind (run row30502Orientation.signs 21 0xb680b320b051b160b680b986b6859863b08261529052b051216054979253b18263526052816021505320) = box30502_15_gram22_run0 :=
  box30502_15_gram22_run0_eq

private def box30502_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram22_run0 0 0 2 3 (103456097360774) false).map Grid.toRows)
private def box30502_15_gram22_left : Option (Grid 12) := box30502_15_gram22_leftRows.map Grid.ofRows
private theorem box30502_15_gram22_left_eq : splitChild? row30502Orientation.signs box30502_15_gram22_run0 0 0 2 3 (103456097360774) false = box30502_15_gram22_left := by decide +kernel

private def box30502_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram22_run0 0 0 2 3 (103456097360774) true).map Grid.toRows)
private def box30502_15_gram22_right : Option (Grid 12) := box30502_15_gram22_rightRows.map Grid.ofRows
private theorem box30502_15_gram22_right_eq : splitChild? row30502Orientation.signs box30502_15_gram22_run0 0 0 2 3 (103456097360774) true = box30502_15_gram22_right := by decide +kernel

private def box30502_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram22_left.bind (run row30502Orientation.signs 15 0x43955431439554314395543143955431a375437592537532703253203120))).map Grid.toRows)
private def box30502_15_gram23_run0 : Option (Grid 12) := box30502_15_gram23_run0Rows.map Grid.ofRows
private theorem box30502_15_gram23_run0_eq : (box30502_15_gram22_left.bind (run row30502Orientation.signs 15 0x43955431439554314395543143955431a375437592537532703253203120)) = box30502_15_gram23_run0 := by decide +kernel

private theorem box30502_15_gram23_run : box30502_15_gram22_left.bind (run row30502Orientation.signs 15 0x43955431439554314395543143955431a375437592537532703253203120) = box30502_15_gram23_run0 :=
  box30502_15_gram23_run0_eq

private def box30502_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram23_run0 0 0 0 5 (162289833655911) false).map Grid.toRows)
private def box30502_15_gram23_left : Option (Grid 12) := box30502_15_gram23_leftRows.map Grid.ofRows
private theorem box30502_15_gram23_left_eq : splitChild? row30502Orientation.signs box30502_15_gram23_run0 0 0 0 5 (162289833655911) false = box30502_15_gram23_left := by decide +kernel

private def box30502_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram23_run0 0 0 0 5 (162289833655911) true).map Grid.toRows)
private def box30502_15_gram23_right : Option (Grid 12) := box30502_15_gram23_rightRows.map Grid.ofRows
private theorem box30502_15_gram23_right_eq : splitChild? row30502Orientation.signs box30502_15_gram23_run0 0 0 0 5 (162289833655911) true = box30502_15_gram23_right := by decide +kernel

private def box30502_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram23_left.bind (run row30502Orientation.signs 32 0xb083807380b2b382b0828732b051873182b0b280b1608720b38680939863b0829052b650b32063207120312081b58593809398639253635290526052b05121505320))).map Grid.toRows)
private def box30502_15_gram24_run0 : Option (Grid 12) := box30502_15_gram24_run0Rows.map Grid.ofRows
private theorem box30502_15_gram24_run0_eq : (box30502_15_gram23_left.bind (run row30502Orientation.signs 32 0xb083807380b2b382b0828732b051873182b0b280b1608720b38680939863b0829052b650b32063207120312081b58593809398639253635290526052b05121505320)) = box30502_15_gram24_run0 := by decide +kernel

private def box30502_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram24_run0.bind (run row30502Orientation.signs 1 0xb083))).map Grid.toRows)
private def box30502_15_gram24_run32 : Option (Grid 12) := box30502_15_gram24_run32Rows.map Grid.ofRows
private theorem box30502_15_gram24_run32_eq : (box30502_15_gram24_run0.bind (run row30502Orientation.signs 1 0xb083)) = box30502_15_gram24_run32 := by decide +kernel

private theorem box30502_15_gram24_run : box30502_15_gram23_left.bind (run row30502Orientation.signs 33 0xb083807380b2b382b0828732b051873182b0b280b1608720b38680939863b0829052b650b32063207120312081b58593809398639253635290526052b05121505320) = box30502_15_gram24_run32 :=
  run_from_eq row30502Orientation.signs 32 1 0xb083807380b2b382b0828732b051873182b0b280b1608720b38680939863b0829052b650b32063207120312081b58593809398639253635290526052b05121505320 box30502_15_gram24_run0_eq (box30502_15_gram24_run32_eq)

def box30502_15_gram24 : Tree 12 := .close 33 0xb083807380b2b382b0828732b051873182b0b280b1608720b38680939863b0829052b650b32063207120312081b58593809398639253635290526052b05121505320
private theorem box30502_15_gram24_checked : box30502_15_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram24_run (by decide +kernel)

private def box30502_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram23_right.bind (run row30502Orientation.signs 32 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863906381b2b0515431b621b680b1607160216076206320312063b8a597a3974395b0658093986397536352615290526052b0515431b621b1606150215075205320))).map Grid.toRows)
private def box30502_15_gram25_run0 : Option (Grid 12) := box30502_15_gram25_run0Rows.map Grid.ofRows
private theorem box30502_15_gram25_run0_eq : (box30502_15_gram23_right.bind (run row30502Orientation.signs 32 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863906381b2b0515431b621b680b1607160216076206320312063b8a597a3974395b0658093986397536352615290526052b0515431b621b1606150215075205320)) = box30502_15_gram25_run0 := by decide +kernel

private def box30502_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram25_run0.bind (run row30502Orientation.signs 32 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863))).map Grid.toRows)
private def box30502_15_gram25_run32 : Option (Grid 12) := box30502_15_gram25_run32Rows.map Grid.ofRows
private theorem box30502_15_gram25_run32_eq : (box30502_15_gram25_run0.bind (run row30502Orientation.signs 32 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863)) = box30502_15_gram25_run32 := by decide +kernel

private def box30502_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram25_run32.bind (run row30502Orientation.signs 15 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b3828732))).map Grid.toRows)
private def box30502_15_gram25_run64 : Option (Grid 12) := box30502_15_gram25_run64Rows.map Grid.ofRows
private theorem box30502_15_gram25_run64_eq : (box30502_15_gram25_run32.bind (run row30502Orientation.signs 15 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b3828732)) = box30502_15_gram25_run64 := by decide +kernel

private theorem box30502_15_gram25_run : box30502_15_gram23_right.bind (run row30502Orientation.signs 79 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863906381b2b0515431b621b680b1607160216076206320312063b8a597a3974395b0658093986397536352615290526052b0515431b621b1606150215075205320) = box30502_15_gram25_run64 :=
  run_from_eq row30502Orientation.signs 32 47 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863906381b2b0515431b621b680b1607160216076206320312063b8a597a3974395b0658093986397536352615290526052b0515431b621b1606150215075205320 box30502_15_gram25_run0_eq (run_from_eq row30502Orientation.signs 32 15 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863 box30502_15_gram25_run32_eq (box30502_15_gram25_run64_eq))

def box30502_15_gram25 : Tree 12 := .close 79 0xb298b9a7986592659574a9549754a5b385b382b3b78397537453b382873275325471b320532074ba32b874954395a375b065a354a5b382b3b283b753b453b3828761b0515431b6808260b160b32071203120b3864395b265b06580939863906381b2b0515431b621b680b1607160216076206320312063b8a597a3974395b0658093986397536352615290526052b0515431b621b1606150215075205320
private theorem box30502_15_gram25_checked : box30502_15_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box30502_15_gram25_run (by decide +kernel)

def box30502_15_gram23 : Tree 12 := .split 15 0x43955431439554314395543143955431a375437592537532703253203120 0 5 (162289833655911) box30502_15_gram24 box30502_15_gram25
private theorem box30502_15_gram23_checked : box30502_15_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram23_run box30502_15_gram23_left_eq box30502_15_gram23_right_eq box30502_15_gram24_checked box30502_15_gram25_checked

private def box30502_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram22_right.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160b320b2958093b982b0829052b932b680716076207520b32071204210a597a397b295437580939863975374539253b982b932983275327032b320632053203120))).map Grid.toRows)
private def box30502_15_gram26_run0 : Option (Grid 12) := box30502_15_gram26_run0Rows.map Grid.ofRows
private theorem box30502_15_gram26_run0_eq : (box30502_15_gram22_right.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160b320b2958093b982b0829052b932b680716076207520b32071204210a597a397b295437580939863975374539253b982b932983275327032b320632053203120)) = box30502_15_gram26_run0 := by decide +kernel

private def box30502_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram26_run0.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160))).map Grid.toRows)
private def box30502_15_gram26_run32 : Option (Grid 12) := box30502_15_gram26_run32Rows.map Grid.ofRows
private theorem box30502_15_gram26_run32_eq : (box30502_15_gram26_run0.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160)) = box30502_15_gram26_run32 := by decide +kernel

private def box30502_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram26_run32.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b6))).map Grid.toRows)
private def box30502_15_gram26_run64 : Option (Grid 12) := box30502_15_gram26_run64Rows.map Grid.ofRows
private theorem box30502_15_gram26_run64_eq : (box30502_15_gram26_run32.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b6)) = box30502_15_gram26_run64 := by decide +kernel

private def box30502_15_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram26_run64.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160))).map Grid.toRows)
private def box30502_15_gram26_run96 : Option (Grid 12) := box30502_15_gram26_run96Rows.map Grid.ofRows
private theorem box30502_15_gram26_run96_eq : (box30502_15_gram26_run64.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160)) = box30502_15_gram26_run96 := by decide +kernel

private def box30502_15_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram26_run96.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9))).map Grid.toRows)
private def box30502_15_gram26_run128 : Option (Grid 12) := box30502_15_gram26_run128Rows.map Grid.ofRows
private theorem box30502_15_gram26_run128_eq : (box30502_15_gram26_run96.bind (run row30502Orientation.signs 32 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9)) = box30502_15_gram26_run128 := by decide +kernel

private def box30502_15_gram26_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram26_run128.bind (run row30502Orientation.signs 5 0x721071ba70baa1b9a0b9))).map Grid.toRows)
private def box30502_15_gram26_run160 : Option (Grid 12) := box30502_15_gram26_run160Rows.map Grid.ofRows
private theorem box30502_15_gram26_run160_eq : (box30502_15_gram26_run128.bind (run row30502Orientation.signs 5 0x721071ba70baa1b9a0b9)) = box30502_15_gram26_run160 := by decide +kernel

private theorem box30502_15_gram26_run : box30502_15_gram22_right.bind (run row30502Orientation.signs 165 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160b320b2958093b982b0829052b932b680716076207520b32071204210a597a397b295437580939863975374539253b982b932983275327032b320632053203120) = box30502_15_gram26_run160 :=
  run_from_eq row30502Orientation.signs 32 133 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160b320b2958093b982b0829052b932b680716076207520b32071204210a597a397b295437580939863975374539253b982b932983275327032b320632053203120 box30502_15_gram26_run0_eq (run_from_eq row30502Orientation.signs 32 101 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160 box30502_15_gram26_run32_eq (run_from_eq row30502Orientation.signs 32 69 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b6 box30502_15_gram26_run64_eq (run_from_eq row30502Orientation.signs 32 37 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160 box30502_15_gram26_run96_eq (run_from_eq row30502Orientation.signs 32 5 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9 box30502_15_gram26_run128_eq (box30502_15_gram26_run160_eq)))))

def box30502_15_gram26 : Tree 12 := .close 165 0x721071ba70baa1b9a0b9b7a9b9a7a197a087b1952195719495749174a95487b3b983b78397537453b382b0829052b9328732753270325471a8b082b087207520b3205320712074baa5b9b7a953b832b8a08792b6958691b574954395b295a954a8b398b387b38093b983b492b982b682b382b0829052b93270325471b051423182b0b680b2808560b160b7208720b320312074baa5b9a0b932b892b64395b295a954809398b280b2b492b982b682b0829052b9325471b051423182b0b680b280b160b720b32074ba92b64395b295809398b2b492b982b682b0829052b932b0515431423182b0b680b160b720b32092b64395b295a974b982b682b082b932b0515431b680b2808260b160b320b2958093b982b0829052b932b680716076207520b32071204210a597a397b295437580939863975374539253b982b932983275327032b320632053203120
private theorem box30502_15_gram26_checked : box30502_15_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box30502_15_gram26_run (by decide +kernel)

def box30502_15_gram22 : Tree 12 := .split 21 0xb680b320b051b160b680b986b6859863b08261529052b051216054979253b18263526052816021505320 2 3 (103456097360774) box30502_15_gram23 box30502_15_gram26
private theorem box30502_15_gram22_checked : box30502_15_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram22_run box30502_15_gram22_left_eq box30502_15_gram22_right_eq box30502_15_gram23_checked box30502_15_gram26_checked

def box30502_15_gram20 : Tree 12 := .split 0 0x0 0 5 (152808028857206) box30502_15_gram21 box30502_15_gram22
private theorem box30502_15_gram20_checked : box30502_15_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram20_run box30502_15_gram20_left_eq box30502_15_gram20_right_eq box30502_15_gram21_checked box30502_15_gram22_checked

def box30502_15_gram10 : Tree 12 := .split 6 0x812081528560605221508520 2 3 (92944708016892) box30502_15_gram11 box30502_15_gram20
theorem box30502_15_gram10_checked : box30502_15_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram10_run box30502_15_gram10_left_eq box30502_15_gram10_right_eq box30502_15_gram11_checked box30502_15_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
