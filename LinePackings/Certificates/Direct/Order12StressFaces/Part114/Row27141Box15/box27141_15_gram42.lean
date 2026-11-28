module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram41_left.bind (run row27141Orientation.signs 13 0x84939043a041b06563a460a49364a16450435461506163416041))).map Grid.toRows)
private def box27141_15_gram42_run0 : Option (Grid 12) := box27141_15_gram42_run0Rows.map Grid.ofRows
private theorem box27141_15_gram42_run0_eq : (box27141_15_gram41_left.bind (run row27141Orientation.signs 13 0x84939043a041b06563a460a49364a16450435461506163416041)) = box27141_15_gram42_run0 := by decide +kernel

private theorem box27141_15_gram42_run : box27141_15_gram41_left.bind (run row27141Orientation.signs 13 0x84939043a041b06563a460a49364a16450435461506163416041) = box27141_15_gram42_run0 :=
  box27141_15_gram42_run0_eq

private def box27141_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram42_run0 0 0 1 6 (132722931492699) false).map Grid.toRows)
private def box27141_15_gram42_left : Option (Grid 12) := box27141_15_gram42_leftRows.map Grid.ofRows
private theorem box27141_15_gram42_left_eq : splitChild? row27141Orientation.signs box27141_15_gram42_run0 0 0 1 6 (132722931492699) false = box27141_15_gram42_left := by decide +kernel

private def box27141_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram42_run0 0 0 1 6 (132722931492699) true).map Grid.toRows)
private def box27141_15_gram42_right : Option (Grid 12) := box27141_15_gram42_rightRows.map Grid.ofRows
private theorem box27141_15_gram42_right_eq : splitChild? row27141Orientation.signs box27141_15_gram42_run0 0 0 1 6 (132722931492699) true = box27141_15_gram42_right := by decide +kernel

private def box27141_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram42_left.bind (run row27141Orientation.signs 10 0x32508694a3648463504354615261506186312160))).map Grid.toRows)
private def box27141_15_gram43_run0 : Option (Grid 12) := box27141_15_gram43_run0Rows.map Grid.ofRows
private theorem box27141_15_gram43_run0_eq : (box27141_15_gram42_left.bind (run row27141Orientation.signs 10 0x32508694a3648463504354615261506186312160)) = box27141_15_gram43_run0 := by decide +kernel

private theorem box27141_15_gram43_run : box27141_15_gram42_left.bind (run row27141Orientation.signs 10 0x32508694a3648463504354615261506186312160) = box27141_15_gram43_run0 :=
  box27141_15_gram43_run0_eq

private def box27141_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram43_run0 0 0 4 6 (-75779329052028) false).map Grid.toRows)
private def box27141_15_gram43_left : Option (Grid 12) := box27141_15_gram43_leftRows.map Grid.ofRows
private theorem box27141_15_gram43_left_eq : splitChild? row27141Orientation.signs box27141_15_gram43_run0 0 0 4 6 (-75779329052028) false = box27141_15_gram43_left := by decide +kernel

private def box27141_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram43_run0 0 0 4 6 (-75779329052028) true).map Grid.toRows)
private def box27141_15_gram43_right : Option (Grid 12) := box27141_15_gram43_rightRows.map Grid.ofRows
private theorem box27141_15_gram43_right_eq : splitChild? row27141Orientation.signs box27141_15_gram43_run0 0 0 4 6 (-75779329052028) true = box27141_15_gram43_right := by decide +kernel

private def box27141_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram43_left.bind (run row27141Orientation.signs 32 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964906454a3a86384637062763298b153618261a6518631a26021603250762073a663a470a460a48694a364a1649164a0648463a653504370625461536163416041))).map Grid.toRows)
private def box27141_15_gram44_run0 : Option (Grid 12) := box27141_15_gram44_run0Rows.map Grid.ofRows
private theorem box27141_15_gram44_run0_eq : (box27141_15_gram43_left.bind (run row27141Orientation.signs 32 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964906454a3a86384637062763298b153618261a6518631a26021603250762073a663a470a460a48694a364a1649164a0648463a653504370625461536163416041)) = box27141_15_gram44_run0 := by decide +kernel

private def box27141_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram44_run0.bind (run row27141Orientation.signs 17 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964))).map Grid.toRows)
private def box27141_15_gram44_run32 : Option (Grid 12) := box27141_15_gram44_run32Rows.map Grid.ofRows
private theorem box27141_15_gram44_run32_eq : (box27141_15_gram44_run0.bind (run row27141Orientation.signs 17 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964)) = box27141_15_gram44_run32 := by decide +kernel

private theorem box27141_15_gram44_run : box27141_15_gram43_left.bind (run row27141Orientation.signs 49 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964906454a3a86384637062763298b153618261a6518631a26021603250762073a663a470a460a48694a364a1649164a0648463a653504370625461536163416041) = box27141_15_gram44_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964906454a3a86384637062763298b153618261a6518631a26021603250762073a663a470a460a48694a364a1649164a0648463a653504370625461536163416041 box27141_15_gram44_run0_eq (box27141_15_gram44_run32_eq)

def box27141_15_gram44 : Tree 12 := .close 49 0x63a886a763a77386a8768694a8638463a65353418621762070a982a797a68694a964906454a3a86384637062763298b153618261a6518631a26021603250762073a663a470a460a48694a364a1649164a0648463a653504370625461536163416041
private theorem box27141_15_gram44_checked : box27141_15_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram44_run (by decide +kernel)

private def box27141_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram43_right.bind (run row27141Orientation.signs 10 0x73a68694846376a286948463a2638694a3646341))).map Grid.toRows)
private def box27141_15_gram45_run0 : Option (Grid 12) := box27141_15_gram45_run0Rows.map Grid.ofRows
private theorem box27141_15_gram45_run0_eq : (box27141_15_gram43_right.bind (run row27141Orientation.signs 10 0x73a68694846376a286948463a2638694a3646341)) = box27141_15_gram45_run0 := by decide +kernel

private theorem box27141_15_gram45_run : box27141_15_gram43_right.bind (run row27141Orientation.signs 10 0x73a68694846376a286948463a2638694a3646341) = box27141_15_gram45_run0 :=
  box27141_15_gram45_run0_eq

private def box27141_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram45_run0 0 0 1 6 (127224651052932) false).map Grid.toRows)
private def box27141_15_gram45_left : Option (Grid 12) := box27141_15_gram45_leftRows.map Grid.ofRows
private theorem box27141_15_gram45_left_eq : splitChild? row27141Orientation.signs box27141_15_gram45_run0 0 0 1 6 (127224651052932) false = box27141_15_gram45_left := by decide +kernel

private def box27141_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram45_run0 0 0 1 6 (127224651052932) true).map Grid.toRows)
private def box27141_15_gram45_right : Option (Grid 12) := box27141_15_gram45_rightRows.map Grid.ofRows
private theorem box27141_15_gram45_right_eq : splitChild? row27141Orientation.signs box27141_15_gram45_run0 0 0 1 6 (127224651052932) true = box27141_15_gram45_right := by decide +kernel

private theorem box27141_15_gram46_run : box27141_15_gram45_left.bind (run row27141Orientation.signs 0 0x0) = box27141_15_gram45_left :=
  run_from_zero row27141Orientation.signs 0 box27141_15_gram45_left

private def box27141_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram45_left 0 0 4 6 (-72500546402141) false).map Grid.toRows)
private def box27141_15_gram46_left : Option (Grid 12) := box27141_15_gram46_leftRows.map Grid.ofRows
private theorem box27141_15_gram46_left_eq : splitChild? row27141Orientation.signs box27141_15_gram45_left 0 0 4 6 (-72500546402141) false = box27141_15_gram46_left := by decide +kernel

private def box27141_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram45_left 0 0 4 6 (-72500546402141) true).map Grid.toRows)
private def box27141_15_gram46_right : Option (Grid 12) := box27141_15_gram46_rightRows.map Grid.ofRows
private theorem box27141_15_gram46_right_eq : splitChild? row27141Orientation.signs box27141_15_gram45_left 0 0 4 6 (-72500546402141) true = box27141_15_gram46_right := by decide +kernel

private def box27141_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram46_left.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694a96493649064a8638463a25391437062763298b15361826152615061a65186312160325073a663a460a48694a3649364a1649164a064a6535361506163416041))).map Grid.toRows)
private def box27141_15_gram47_run0 : Option (Grid 12) := box27141_15_gram47_run0Rows.map Grid.ofRows
private theorem box27141_15_gram47_run0_eq : (box27141_15_gram46_left.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694a96493649064a8638463a25391437062763298b15361826152615061a65186312160325073a663a460a48694a3649364a1649164a064a6535361506163416041)) = box27141_15_gram47_run0 := by decide +kernel

private def box27141_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram47_run0.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694))).map Grid.toRows)
private def box27141_15_gram47_run32 : Option (Grid 12) := box27141_15_gram47_run32Rows.map Grid.ofRows
private theorem box27141_15_gram47_run32_eq : (box27141_15_gram47_run0.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694)) = box27141_15_gram47_run32 := by decide +kernel

private def box27141_15_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram47_run32.bind (run row27141Orientation.signs 12 0xa38773a67386a8768694a863846386a2763298b132a082a7))).map Grid.toRows)
private def box27141_15_gram47_run64 : Option (Grid 12) := box27141_15_gram47_run64Rows.map Grid.ofRows
private theorem box27141_15_gram47_run64_eq : (box27141_15_gram47_run32.bind (run row27141Orientation.signs 12 0xa38773a67386a8768694a863846386a2763298b132a082a7)) = box27141_15_gram47_run64 := by decide +kernel

private theorem box27141_15_gram47_run : box27141_15_gram46_left.bind (run row27141Orientation.signs 76 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694a96493649064a8638463a25391437062763298b15361826152615061a65186312160325073a663a460a48694a3649364a1649164a064a6535361506163416041) = box27141_15_gram47_run64 :=
  run_from_eq row27141Orientation.signs 32 44 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694a96493649064a8638463a25391437062763298b15361826152615061a65186312160325073a663a460a48694a3649364a1649164a064a6535361506163416041 box27141_15_gram47_run0_eq (run_from_eq row27141Orientation.signs 32 12 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694 box27141_15_gram47_run32_eq (box27141_15_gram47_run64_eq))

def box27141_15_gram47 : Tree 12 := .close 76 0xa38773a67386a8768694a863846386a2763298b132a082a7a28773a67386b1658694a8638463a263763298b1b6918261862132a082a7a2877386b1658694a8638463a2639143b691826186213250762070a982a797a68694a96493649064a8638463a25391437062763298b15361826152615061a65186312160325073a663a460a48694a3649364a1649164a064a6535361506163416041
private theorem box27141_15_gram47_checked : box27141_15_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram47_run (by decide +kernel)

private def box27141_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram46_right.bind (run row27141Orientation.signs 11 0x98b1b165b691b49091439043b0919364916490646341))).map Grid.toRows)
private def box27141_15_gram48_run0 : Option (Grid 12) := box27141_15_gram48_run0Rows.map Grid.ofRows
private theorem box27141_15_gram48_run0_eq : (box27141_15_gram46_right.bind (run row27141Orientation.signs 11 0x98b1b165b691b49091439043b0919364916490646341)) = box27141_15_gram48_run0 := by decide +kernel

private theorem box27141_15_gram48_run : box27141_15_gram46_right.bind (run row27141Orientation.signs 11 0x98b1b165b691b49091439043b0919364916490646341) = box27141_15_gram48_run0 :=
  box27141_15_gram48_run0_eq

private def box27141_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram48_run0 0 0 1 6 (124475510833048) false).map Grid.toRows)
private def box27141_15_gram48_left : Option (Grid 12) := box27141_15_gram48_leftRows.map Grid.ofRows
private theorem box27141_15_gram48_left_eq : splitChild? row27141Orientation.signs box27141_15_gram48_run0 0 0 1 6 (124475510833048) false = box27141_15_gram48_left := by decide +kernel

private def box27141_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram48_run0 0 0 1 6 (124475510833048) true).map Grid.toRows)
private def box27141_15_gram48_right : Option (Grid 12) := box27141_15_gram48_rightRows.map Grid.ofRows
private theorem box27141_15_gram48_right_eq : splitChild? row27141Orientation.signs box27141_15_gram48_run0 0 0 1 6 (124475510833048) true = box27141_15_gram48_right := by decide +kernel

private def box27141_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram48_left.bind (run row27141Orientation.signs 32 0x32b882a7b296b3a5b6849264a8638463a2634263a653ba90b49032508640b06586948094b084a964a3649064806484635263a653a05353615061634160418631))).map Grid.toRows)
private def box27141_15_gram49_run0 : Option (Grid 12) := box27141_15_gram49_run0Rows.map Grid.ofRows
private theorem box27141_15_gram49_run0_eq : (box27141_15_gram48_left.bind (run row27141Orientation.signs 32 0x32b882a7b296b3a5b6849264a8638463a2634263a653ba90b49032508640b06586948094b084a964a3649064806484635263a653a05353615061634160418631)) = box27141_15_gram49_run0 := by decide +kernel

private theorem box27141_15_gram49_run : box27141_15_gram48_left.bind (run row27141Orientation.signs 32 0x32b882a7b296b3a5b6849264a8638463a2634263a653ba90b49032508640b06586948094b084a964a3649064806484635263a653a05353615061634160418631) = box27141_15_gram49_run0 :=
  box27141_15_gram49_run0_eq

def box27141_15_gram49 : Tree 12 := .close 32 0x32b882a7b296b3a5b6849264a8638463a2634263a653ba90b49032508640b06586948094b084a964a3649064806484635263a653a05353615061634160418631
private theorem box27141_15_gram49_checked : box27141_15_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram49_run (by decide +kernel)

private def box27141_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram48_right.bind (run row27141Orientation.signs 26 0xa062a287a86382618621216082a78694a8638463a263a65398b1826160313250b16586949164b691536150616341604186316031))).map Grid.toRows)
private def box27141_15_gram50_run0 : Option (Grid 12) := box27141_15_gram50_run0Rows.map Grid.ofRows
private theorem box27141_15_gram50_run0_eq : (box27141_15_gram48_right.bind (run row27141Orientation.signs 26 0xa062a287a86382618621216082a78694a8638463a263a65398b1826160313250b16586949164b691536150616341604186316031)) = box27141_15_gram50_run0 := by decide +kernel

private theorem box27141_15_gram50_run : box27141_15_gram48_right.bind (run row27141Orientation.signs 26 0xa062a287a86382618621216082a78694a8638463a263a65398b1826160313250b16586949164b691536150616341604186316031) = box27141_15_gram50_run0 :=
  box27141_15_gram50_run0_eq

def box27141_15_gram50 : Tree 12 := .close 26 0xa062a287a86382618621216082a78694a8638463a263a65398b1826160313250b16586949164b691536150616341604186316031
private theorem box27141_15_gram50_checked : box27141_15_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram50_run (by decide +kernel)

def box27141_15_gram48 : Tree 12 := .split 11 0x98b1b165b691b49091439043b0919364916490646341 1 6 (124475510833048) box27141_15_gram49 box27141_15_gram50
private theorem box27141_15_gram48_checked : box27141_15_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram48_run box27141_15_gram48_left_eq box27141_15_gram48_right_eq box27141_15_gram49_checked box27141_15_gram50_checked

def box27141_15_gram46 : Tree 12 := .split 0 0x0 4 6 (-72500546402141) box27141_15_gram47 box27141_15_gram48
private theorem box27141_15_gram46_checked : box27141_15_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram46_run box27141_15_gram46_left_eq box27141_15_gram46_right_eq box27141_15_gram47_checked box27141_15_gram48_checked

private def box27141_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram45_right.bind (run row27141Orientation.signs 32 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463a2637062763298b1a651504186212160325082a773a6b16571a48694a364a16491649064a8638463a263a65350437632b6915461536182615061634160418631))).map Grid.toRows)
private def box27141_15_gram51_run0 : Option (Grid 12) := box27141_15_gram51_run0Rows.map Grid.ofRows
private theorem box27141_15_gram51_run0_eq : (box27141_15_gram45_right.bind (run row27141Orientation.signs 32 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463a2637062763298b1a651504186212160325082a773a6b16571a48694a364a16491649064a8638463a263a65350437632b6915461536182615061634160418631)) = box27141_15_gram51_run0 := by decide +kernel

private def box27141_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram51_run0.bind (run row27141Orientation.signs 23 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463))).map Grid.toRows)
private def box27141_15_gram51_run32 : Option (Grid 12) := box27141_15_gram51_run32Rows.map Grid.ofRows
private theorem box27141_15_gram51_run32_eq : (box27141_15_gram51_run0.bind (run row27141Orientation.signs 23 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463)) = box27141_15_gram51_run32 := by decide +kernel

private theorem box27141_15_gram51_run : box27141_15_gram45_right.bind (run row27141Orientation.signs 55 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463a2637062763298b1a651504186212160325082a773a6b16571a48694a364a16491649064a8638463a263a65350437632b6915461536182615061634160418631) = box27141_15_gram51_run32 :=
  run_from_eq row27141Orientation.signs 32 23 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463a2637062763298b1a651504186212160325082a773a6b16571a48694a364a16491649064a8638463a263a65350437632b6915461536182615061634160418631 box27141_15_gram51_run0_eq (box27141_15_gram51_run32_eq)

def box27141_15_gram51 : Tree 12 := .close 55 0xa620a097a28797a6a863706276329781826186213250713071a970a982a797a673a673868694a9649864a8638463a2637062763298b1a651504186212160325082a773a6b16571a48694a364a16491649064a8638463a263a65350437632b6915461536182615061634160418631
private theorem box27141_15_gram51_checked : box27141_15_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram51_run (by decide +kernel)

def box27141_15_gram45 : Tree 12 := .split 10 0x73a68694846376a286948463a2638694a3646341 1 6 (127224651052932) box27141_15_gram46 box27141_15_gram51
private theorem box27141_15_gram45_checked : box27141_15_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram45_run box27141_15_gram45_left_eq box27141_15_gram45_right_eq box27141_15_gram46_checked box27141_15_gram51_checked

def box27141_15_gram43 : Tree 12 := .split 10 0x32508694a3648463504354615261506186312160 4 6 (-75779329052028) box27141_15_gram44 box27141_15_gram45
private theorem box27141_15_gram43_checked : box27141_15_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram43_run box27141_15_gram43_left_eq box27141_15_gram43_right_eq box27141_15_gram44_checked box27141_15_gram45_checked

private def box27141_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram42_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_15_gram52_run0 : Option (Grid 12) := box27141_15_gram52_run0Rows.map Grid.ofRows
private theorem box27141_15_gram52_run0_eq : (box27141_15_gram42_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_15_gram52_run0 := by decide +kernel

private theorem box27141_15_gram52_run : box27141_15_gram42_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_15_gram52_run0 :=
  box27141_15_gram52_run0_eq

def box27141_15_gram52 : Tree 12 := .close 1 0x6041
private theorem box27141_15_gram52_checked : box27141_15_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram52_run (by decide +kernel)

def box27141_15_gram42 : Tree 12 := .split 13 0x84939043a041b06563a460a49364a16450435461506163416041 1 6 (132722931492699) box27141_15_gram43 box27141_15_gram52
theorem box27141_15_gram42_checked : box27141_15_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram42_run box27141_15_gram42_left_eq box27141_15_gram42_right_eq box27141_15_gram43_checked box27141_15_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
