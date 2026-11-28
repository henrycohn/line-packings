module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram245_left.bind (run row30328Orientation.signs 7 0xa8b5a1b5b2a5ba75637232707250))).map Grid.toRows)
private def box30328_25_gram246_run0 : Option (Grid 12) := box30328_25_gram246_run0Rows.map Grid.ofRows
private theorem box30328_25_gram246_run0_eq : (box30328_25_gram245_left.bind (run row30328Orientation.signs 7 0xa8b5a1b5b2a5ba75637232707250)) = box30328_25_gram246_run0 := by decide +kernel

private theorem box30328_25_gram246_run : box30328_25_gram245_left.bind (run row30328Orientation.signs 7 0xa8b5a1b5b2a5ba75637232707250) = box30328_25_gram246_run0 :=
  box30328_25_gram246_run0_eq

private def box30328_25_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram246_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram246_left : Option (Grid 12) := box30328_25_gram246_leftRows.map Grid.ofRows
private theorem box30328_25_gram246_left_eq : splitChild? row30328Orientation.signs box30328_25_gram246_run0 0 0 0 7 (106521794291261) false = box30328_25_gram246_left := by decide +kernel

private def box30328_25_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram246_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram246_right : Option (Grid 12) := box30328_25_gram246_rightRows.map Grid.ofRows
private theorem box30328_25_gram246_right_eq : splitChild? row30328Orientation.signs box30328_25_gram246_run0 0 0 0 7 (106521794291261) true = box30328_25_gram246_right := by decide +kernel

private theorem box30328_25_gram247_run : box30328_25_gram246_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram246_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram246_left

private def box30328_25_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram246_left 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram247_left : Option (Grid 12) := box30328_25_gram247_leftRows.map Grid.ofRows
private theorem box30328_25_gram247_left_eq : splitChild? row30328Orientation.signs box30328_25_gram246_left 0 0 0 5 (129203739988456) false = box30328_25_gram247_left := by decide +kernel

private def box30328_25_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram246_left 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram247_right : Option (Grid 12) := box30328_25_gram247_rightRows.map Grid.ofRows
private theorem box30328_25_gram247_right_eq : splitChild? row30328Orientation.signs box30328_25_gram246_left 0 0 0 5 (129203739988456) true = box30328_25_gram247_right := by decide +kernel

private def box30328_25_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram247_left.bind (run row30328Orientation.signs 32 0x607272b5b25043b8b073a67271b0b370b073b3a0a372a072a051a1b072a0327071a5b073a072b052b3a072a0b210b073b052a051b3a0b2a0a120b0a5a372a072b052a051327072502150))).map Grid.toRows)
private def box30328_25_gram248_run0 : Option (Grid 12) := box30328_25_gram248_run0Rows.map Grid.ofRows
private theorem box30328_25_gram248_run0_eq : (box30328_25_gram247_left.bind (run row30328Orientation.signs 32 0x607272b5b25043b8b073a67271b0b370b073b3a0a372a072a051a1b072a0327071a5b073a072b052b3a072a0b210b073b052a051b3a0b2a0a120b0a5a372a072b052a051327072502150)) = box30328_25_gram248_run0 := by decide +kernel

private def box30328_25_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram248_run0.bind (run row30328Orientation.signs 5 0x607272b5b25043b8b073))).map Grid.toRows)
private def box30328_25_gram248_run32 : Option (Grid 12) := box30328_25_gram248_run32Rows.map Grid.ofRows
private theorem box30328_25_gram248_run32_eq : (box30328_25_gram248_run0.bind (run row30328Orientation.signs 5 0x607272b5b25043b8b073)) = box30328_25_gram248_run32 := by decide +kernel

private theorem box30328_25_gram248_run : box30328_25_gram247_left.bind (run row30328Orientation.signs 37 0x607272b5b25043b8b073a67271b0b370b073b3a0a372a072a051a1b072a0327071a5b073a072b052b3a072a0b210b073b052a051b3a0b2a0a120b0a5a372a072b052a051327072502150) = box30328_25_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x607272b5b25043b8b073a67271b0b370b073b3a0a372a072a051a1b072a0327071a5b073a072b052b3a072a0b210b073b052a051b3a0b2a0a120b0a5a372a072b052a051327072502150 box30328_25_gram248_run0_eq (box30328_25_gram248_run32_eq)

private def box30328_25_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram248_run32 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram248_left : Option (Grid 12) := box30328_25_gram248_leftRows.map Grid.ofRows
private theorem box30328_25_gram248_left_eq : splitChild? row30328Orientation.signs box30328_25_gram248_run32 0 0 5 7 (-198336643183669) false = box30328_25_gram248_left := by decide +kernel

private def box30328_25_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram248_run32 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram248_right : Option (Grid 12) := box30328_25_gram248_rightRows.map Grid.ofRows
private theorem box30328_25_gram248_right_eq : splitChild? row30328Orientation.signs box30328_25_gram248_run32 0 0 5 7 (-198336643183669) true = box30328_25_gram248_right := by decide +kernel

private def box30328_25_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram248_left.bind (run row30328Orientation.signs 6 0x8073875374b153b731b771a5))).map Grid.toRows)
private def box30328_25_gram249_run0 : Option (Grid 12) := box30328_25_gram249_run0Rows.map Grid.ofRows
private theorem box30328_25_gram249_run0_eq : (box30328_25_gram248_left.bind (run row30328Orientation.signs 6 0x8073875374b153b731b771a5)) = box30328_25_gram249_run0 := by decide +kernel

private theorem box30328_25_gram249_run : box30328_25_gram248_left.bind (run row30328Orientation.signs 6 0x8073875374b153b731b771a5) = box30328_25_gram249_run0 :=
  box30328_25_gram249_run0_eq

private def box30328_25_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram249_run0 0 0 0 7 (100851307866962) false).map Grid.toRows)
private def box30328_25_gram249_left : Option (Grid 12) := box30328_25_gram249_leftRows.map Grid.ofRows
private theorem box30328_25_gram249_left_eq : splitChild? row30328Orientation.signs box30328_25_gram249_run0 0 0 0 7 (100851307866962) false = box30328_25_gram249_left := by decide +kernel

private def box30328_25_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram249_run0 0 0 0 7 (100851307866962) true).map Grid.toRows)
private def box30328_25_gram249_right : Option (Grid 12) := box30328_25_gram249_rightRows.map Grid.ofRows
private theorem box30328_25_gram249_right_eq : splitChild? row30328Orientation.signs box30328_25_gram249_run0 0 0 0 7 (100851307866962) true = box30328_25_gram249_right := by decide +kernel

private def box30328_25_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram249_left.bind (run row30328Orientation.signs 32 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b882767483a2538672a372873243b882b68653a2538253a372637265b086706570b4104210321053b787b3b07380738753657260724031b37053703170725071508230))).map Grid.toRows)
private def box30328_25_gram250_run0 : Option (Grid 12) := box30328_25_gram250_run0Rows.map Grid.ofRows
private theorem box30328_25_gram250_run0_eq : (box30328_25_gram249_left.bind (run row30328Orientation.signs 32 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b882767483a2538672a372873243b882b68653a2538253a372637265b086706570b4104210321053b787b3b07380738753657260724031b37053703170725071508230)) = box30328_25_gram250_run0 := by decide +kernel

private def box30328_25_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram250_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b88276))).map Grid.toRows)
private def box30328_25_gram250_run32 : Option (Grid 12) := box30328_25_gram250_run32Rows.map Grid.ofRows
private theorem box30328_25_gram250_run32_eq : (box30328_25_gram250_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b88276)) = box30328_25_gram250_run32 := by decide +kernel

private def box30328_25_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram250_run32.bind (run row30328Orientation.signs 10 0xa28442a34263a253a48253824382a372a8328532))).map Grid.toRows)
private def box30328_25_gram250_run64 : Option (Grid 12) := box30328_25_gram250_run64Rows.map Grid.ofRows
private theorem box30328_25_gram250_run64_eq : (box30328_25_gram250_run32.bind (run row30328Orientation.signs 10 0xa28442a34263a253a48253824382a372a8328532)) = box30328_25_gram250_run64 := by decide +kernel

private theorem box30328_25_gram250_run : box30328_25_gram249_left.bind (run row30328Orientation.signs 74 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b882767483a2538672a372873243b882b68653a2538253a372637265b086706570b4104210321053b787b3b07380738753657260724031b37053703170725071508230) = box30328_25_gram250_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b882767483a2538672a372873243b882b68653a2538253a372637265b086706570b4104210321053b787b3b07380738753657260724031b37053703170725071508230 box30328_25_gram250_run0_eq (run_from_eq row30328Orientation.signs 32 10 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b88276 box30328_25_gram250_run32_eq (box30328_25_gram250_run64_eq))

def box30328_25_gram250 : Tree 12 := .close 74 0xa28442a34263a253a48253824382a372a83285324271643161b074806370a850875031508730612064a963b882767483807360737263a253825353828672a372876280528732a63276328532a432427163b882767483a2538672a372873243b882b68653a2538253a372637265b086706570b4104210321053b787b3b07380738753657260724031b37053703170725071508230
private theorem box30328_25_gram250_checked : box30328_25_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram250_run (by decide +kernel)

private def box30328_25_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram249_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram251_run0 : Option (Grid 12) := box30328_25_gram251_run0Rows.map Grid.ofRows
private theorem box30328_25_gram251_run0_eq : (box30328_25_gram249_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram251_run0 := by decide +kernel

private theorem box30328_25_gram251_run : box30328_25_gram249_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram251_run0 :=
  box30328_25_gram251_run0_eq

def box30328_25_gram251 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram251_checked : box30328_25_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram251_run (by decide +kernel)

def box30328_25_gram249 : Tree 12 := .split 6 0x8073875374b153b731b771a5 0 7 (100851307866962) box30328_25_gram250 box30328_25_gram251
private theorem box30328_25_gram249_checked : box30328_25_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram248_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram249_run box30328_25_gram249_left_eq box30328_25_gram249_right_eq box30328_25_gram250_checked box30328_25_gram251_checked

private def box30328_25_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram248_right.bind (run row30328Orientation.signs 11 0x63b886a08073a8538753a3b753b731b7a0b571a5ba75))).map Grid.toRows)
private def box30328_25_gram252_run0 : Option (Grid 12) := box30328_25_gram252_run0Rows.map Grid.ofRows
private theorem box30328_25_gram252_run0_eq : (box30328_25_gram248_right.bind (run row30328Orientation.signs 11 0x63b886a08073a8538753a3b753b731b7a0b571a5ba75)) = box30328_25_gram252_run0 := by decide +kernel

private theorem box30328_25_gram252_run : box30328_25_gram248_right.bind (run row30328Orientation.signs 11 0x63b886a08073a8538753a3b753b731b7a0b571a5ba75) = box30328_25_gram252_run0 :=
  box30328_25_gram252_run0_eq

private def box30328_25_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram252_run0 0 0 0 7 (100851307866962) false).map Grid.toRows)
private def box30328_25_gram252_left : Option (Grid 12) := box30328_25_gram252_leftRows.map Grid.ofRows
private theorem box30328_25_gram252_left_eq : splitChild? row30328Orientation.signs box30328_25_gram252_run0 0 0 0 7 (100851307866962) false = box30328_25_gram252_left := by decide +kernel

private def box30328_25_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram252_run0 0 0 0 7 (100851307866962) true).map Grid.toRows)
private def box30328_25_gram252_right : Option (Grid 12) := box30328_25_gram252_rightRows.map Grid.ofRows
private theorem box30328_25_gram252_right_eq : splitChild? row30328Orientation.signs box30328_25_gram252_run0 0 0 0 7 (100851307866962) true = box30328_25_gram252_right := by decide +kernel

private def box30328_25_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram252_left.bind (run row30328Orientation.signs 32 0x732072863276768563857285658386538253538287328532653263b86587827686726372873282b68672873272a082b687b386738753a2538253a3726372b3708230321053b787b3b073b370317071207210))).map Grid.toRows)
private def box30328_25_gram253_run0 : Option (Grid 12) := box30328_25_gram253_run0Rows.map Grid.ofRows
private theorem box30328_25_gram253_run0_eq : (box30328_25_gram252_left.bind (run row30328Orientation.signs 32 0x732072863276768563857285658386538253538287328532653263b86587827686726372873282b68672873272a082b687b386738753a2538253a3726372b3708230321053b787b3b073b370317071207210)) = box30328_25_gram253_run0 := by decide +kernel

private def box30328_25_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram253_run0.bind (run row30328Orientation.signs 9 0x732072863276768563857285658386538253))).map Grid.toRows)
private def box30328_25_gram253_run32 : Option (Grid 12) := box30328_25_gram253_run32Rows.map Grid.ofRows
private theorem box30328_25_gram253_run32_eq : (box30328_25_gram253_run0.bind (run row30328Orientation.signs 9 0x732072863276768563857285658386538253)) = box30328_25_gram253_run32 := by decide +kernel

private theorem box30328_25_gram253_run : box30328_25_gram252_left.bind (run row30328Orientation.signs 41 0x732072863276768563857285658386538253538287328532653263b86587827686726372873282b68672873272a082b687b386738753a2538253a3726372b3708230321053b787b3b073b370317071207210) = box30328_25_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x732072863276768563857285658386538253538287328532653263b86587827686726372873282b68672873272a082b687b386738753a2538253a3726372b3708230321053b787b3b073b370317071207210 box30328_25_gram253_run0_eq (box30328_25_gram253_run32_eq)

def box30328_25_gram253 : Tree 12 := .close 41 0x732072863276768563857285658386538253538287328532653263b86587827686726372873282b68672873272a082b687b386738753a2538253a3726372b3708230321053b787b3b073b370317071207210
private theorem box30328_25_gram253_checked : box30328_25_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram253_run (by decide +kernel)

private def box30328_25_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram252_right.bind (run row30328Orientation.signs 32 0x8073876280527632853263b87286827687658653825387326532321063b853b782b672b5865365b086a065a0b37063703170b25082307120b07380736572a07260727230))).map Grid.toRows)
private def box30328_25_gram254_run0 : Option (Grid 12) := box30328_25_gram254_run0Rows.map Grid.ofRows
private theorem box30328_25_gram254_run0_eq : (box30328_25_gram252_right.bind (run row30328Orientation.signs 32 0x8073876280527632853263b87286827687658653825387326532321063b853b782b672b5865365b086a065a0b37063703170b25082307120b07380736572a07260727230)) = box30328_25_gram254_run0 := by decide +kernel

private def box30328_25_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram254_run0.bind (run row30328Orientation.signs 2 0x80738762))).map Grid.toRows)
private def box30328_25_gram254_run32 : Option (Grid 12) := box30328_25_gram254_run32Rows.map Grid.ofRows
private theorem box30328_25_gram254_run32_eq : (box30328_25_gram254_run0.bind (run row30328Orientation.signs 2 0x80738762)) = box30328_25_gram254_run32 := by decide +kernel

private theorem box30328_25_gram254_run : box30328_25_gram252_right.bind (run row30328Orientation.signs 34 0x8073876280527632853263b87286827687658653825387326532321063b853b782b672b5865365b086a065a0b37063703170b25082307120b07380736572a07260727230) = box30328_25_gram254_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8073876280527632853263b87286827687658653825387326532321063b853b782b672b5865365b086a065a0b37063703170b25082307120b07380736572a07260727230 box30328_25_gram254_run0_eq (box30328_25_gram254_run32_eq)

def box30328_25_gram254 : Tree 12 := .close 34 0x8073876280527632853263b87286827687658653825387326532321063b853b782b672b5865365b086a065a0b37063703170b25082307120b07380736572a07260727230
private theorem box30328_25_gram254_checked : box30328_25_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram252_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram254_run (by decide +kernel)

def box30328_25_gram252 : Tree 12 := .split 11 0x63b886a08073a8538753a3b753b731b7a0b571a5ba75 0 7 (100851307866962) box30328_25_gram253 box30328_25_gram254
private theorem box30328_25_gram252_checked : box30328_25_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram248_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram252_run box30328_25_gram252_left_eq box30328_25_gram252_right_eq box30328_25_gram253_checked box30328_25_gram254_checked

def box30328_25_gram248 : Tree 12 := .split 37 0x607272b5b25043b8b073a67271b0b370b073b3a0a372a072a051a1b072a0327071a5b073a072b052b3a072a0b210b073b052a051b3a0b2a0a120b0a5a372a072b052a051327072502150 5 7 (-198336643183669) box30328_25_gram249 box30328_25_gram252
private theorem box30328_25_gram248_checked : box30328_25_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram248_run box30328_25_gram248_left_eq box30328_25_gram248_right_eq box30328_25_gram249_checked box30328_25_gram252_checked

private def box30328_25_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram247_right.bind (run row30328Orientation.signs 15 0xa051b3a0a0b5b0a5a672a372a1726072b052b271a0513270725071502150))).map Grid.toRows)
private def box30328_25_gram255_run0 : Option (Grid 12) := box30328_25_gram255_run0Rows.map Grid.ofRows
private theorem box30328_25_gram255_run0_eq : (box30328_25_gram247_right.bind (run row30328Orientation.signs 15 0xa051b3a0a0b5b0a5a672a372a1726072b052b271a0513270725071502150)) = box30328_25_gram255_run0 := by decide +kernel

private theorem box30328_25_gram255_run : box30328_25_gram247_right.bind (run row30328Orientation.signs 15 0xa051b3a0a0b5b0a5a672a372a1726072b052b271a0513270725071502150) = box30328_25_gram255_run0 :=
  box30328_25_gram255_run0_eq

private def box30328_25_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram255_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram255_left : Option (Grid 12) := box30328_25_gram255_leftRows.map Grid.ofRows
private theorem box30328_25_gram255_left_eq : splitChild? row30328Orientation.signs box30328_25_gram255_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram255_left := by decide +kernel

private def box30328_25_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram255_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram255_right : Option (Grid 12) := box30328_25_gram255_rightRows.map Grid.ofRows
private theorem box30328_25_gram255_right_eq : splitChild? row30328Orientation.signs box30328_25_gram255_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram255_right := by decide +kernel

private def box30328_25_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram255_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram256_run0 : Option (Grid 12) := box30328_25_gram256_run0Rows.map Grid.ofRows
private theorem box30328_25_gram256_run0_eq : (box30328_25_gram255_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram256_run0 := by decide +kernel

private theorem box30328_25_gram256_run : box30328_25_gram255_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram256_run0 :=
  box30328_25_gram256_run0_eq

def box30328_25_gram256 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram256_checked : box30328_25_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram256_run (by decide +kernel)

private def box30328_25_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram255_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a372807387538230321043b853b7b3703170b41031b7a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_25_gram257_run0 : Option (Grid 12) := box30328_25_gram257_run0Rows.map Grid.ofRows
private theorem box30328_25_gram257_run0_eq : (box30328_25_gram255_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a372807387538230321043b853b7b3703170b41031b7a0b571a5b0a5ba75807387535370)) = box30328_25_gram257_run0 := by decide +kernel

private theorem box30328_25_gram257_run : box30328_25_gram255_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a372807387538230321043b853b7b3703170b41031b7a0b571a5b0a5ba75807387535370) = box30328_25_gram257_run0 :=
  box30328_25_gram257_run0_eq

private def box30328_25_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram257_run0 0 0 0 5 (134874226412755) false).map Grid.toRows)
private def box30328_25_gram257_left : Option (Grid 12) := box30328_25_gram257_leftRows.map Grid.ofRows
private theorem box30328_25_gram257_left_eq : splitChild? row30328Orientation.signs box30328_25_gram257_run0 0 0 0 5 (134874226412755) false = box30328_25_gram257_left := by decide +kernel

private def box30328_25_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram257_run0 0 0 0 5 (134874226412755) true).map Grid.toRows)
private def box30328_25_gram257_right : Option (Grid 12) := box30328_25_gram257_rightRows.map Grid.ofRows
private theorem box30328_25_gram257_right_eq : splitChild? row30328Orientation.signs box30328_25_gram257_run0 0 0 0 5 (134874226412755) true = box30328_25_gram257_right := by decide +kernel

private def box30328_25_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram257_left.bind (run row30328Orientation.signs 32 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672a3728762805287326532a43263b843b853b782b68653a2538253a37263724231403165b065a0b3703120b4103210b0a56072b0524251a0515370725071502150))).map Grid.toRows)
private def box30328_25_gram258_run0 : Option (Grid 12) := box30328_25_gram258_run0Rows.map Grid.ofRows
private theorem box30328_25_gram258_run0_eq : (box30328_25_gram257_left.bind (run row30328Orientation.signs 32 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672a3728762805287326532a43263b843b853b782b68653a2538253a37263724231403165b065a0b3703120b4103210b0a56072b0524251a0515370725071502150)) = box30328_25_gram258_run0 := by decide +kernel

private def box30328_25_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram258_run0.bind (run row30328Orientation.signs 32 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672))).map Grid.toRows)
private def box30328_25_gram258_run32 : Option (Grid 12) := box30328_25_gram258_run32Rows.map Grid.ofRows
private theorem box30328_25_gram258_run32_eq : (box30328_25_gram258_run0.bind (run row30328Orientation.signs 32 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672)) = box30328_25_gram258_run32 := by decide +kernel

private def box30328_25_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram258_run32.bind (run row30328Orientation.signs 15 0xa43242717461436174807180815061503150873076306520612064a96587))).map Grid.toRows)
private def box30328_25_gram258_run64 : Option (Grid 12) := box30328_25_gram258_run64Rows.map Grid.ofRows
private theorem box30328_25_gram258_run64_eq : (box30328_25_gram258_run32.bind (run row30328Orientation.signs 15 0xa43242717461436174807180815061503150873076306520612064a96587)) = box30328_25_gram258_run64 := by decide +kernel

private theorem box30328_25_gram258_run : box30328_25_gram257_left.bind (run row30328Orientation.signs 79 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672a3728762805287326532a43263b843b853b782b68653a2538253a37263724231403165b065a0b3703120b4103210b0a56072b0524251a0515370725071502150) = box30328_25_gram258_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672a3728762805287326532a43263b843b853b782b68653a2538253a37263724231403165b065a0b3703120b4103210b0a56072b0524251a0515370725071502150 box30328_25_gram258_run0_eq (run_from_eq row30328Orientation.signs 32 15 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672 box30328_25_gram258_run32_eq (box30328_25_gram258_run64_eq))

def box30328_25_gram258 : Tree 12 := .close 79 0xa43242717461436174807180815061503150873076306520612064a96587728663858765807360738653a2538253a4825382a372637280526052a8328732a6327632853265324271a85063b8658782768765658374838073a25382538672a3728762805287326532a43263b843b853b782b68653a2538253a37263724231403165b065a0b3703120b4103210b0a56072b0524251a0515370725071502150
private theorem box30328_25_gram258_checked : box30328_25_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram258_run (by decide +kernel)

private def box30328_25_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram257_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram259_run0 : Option (Grid 12) := box30328_25_gram259_run0Rows.map Grid.ofRows
private theorem box30328_25_gram259_run0_eq : (box30328_25_gram257_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram259_run0 := by decide +kernel

private theorem box30328_25_gram259_run : box30328_25_gram257_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram259_run0 :=
  box30328_25_gram259_run0_eq

def box30328_25_gram259 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram259_checked : box30328_25_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram259_run (by decide +kernel)

def box30328_25_gram257 : Tree 12 := .split 21 0x63b886a0a853a372807387538230321043b853b7b3703170b41031b7a0b571a5b0a5ba75807387535370 0 5 (134874226412755) box30328_25_gram258 box30328_25_gram259
private theorem box30328_25_gram257_checked : box30328_25_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram257_run box30328_25_gram257_left_eq box30328_25_gram257_right_eq box30328_25_gram258_checked box30328_25_gram259_checked

def box30328_25_gram255 : Tree 12 := .split 15 0xa051b3a0a0b5b0a5a672a372a1726072b052b271a0513270725071502150 5 7 (-198336643183669) box30328_25_gram256 box30328_25_gram257
private theorem box30328_25_gram255_checked : box30328_25_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram255_run box30328_25_gram255_left_eq box30328_25_gram255_right_eq box30328_25_gram256_checked box30328_25_gram257_checked

def box30328_25_gram247 : Tree 12 := .split 0 0x0 0 5 (129203739988456) box30328_25_gram248 box30328_25_gram255
private theorem box30328_25_gram247_checked : box30328_25_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram247_run box30328_25_gram247_left_eq box30328_25_gram247_right_eq box30328_25_gram248_checked box30328_25_gram255_checked

private def box30328_25_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram246_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a76572a372a072327072507230))).map Grid.toRows)
private def box30328_25_gram260_run0 : Option (Grid 12) := box30328_25_gram260_run0Rows.map Grid.ofRows
private theorem box30328_25_gram260_run0_eq : (box30328_25_gram246_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a76572a372a072327072507230)) = box30328_25_gram260_run0 := by decide +kernel

private theorem box30328_25_gram260_run : box30328_25_gram246_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a76572a372a072327072507230) = box30328_25_gram260_run0 :=
  box30328_25_gram260_run0_eq

private def box30328_25_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram260_run0 0 0 0 5 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram260_left : Option (Grid 12) := box30328_25_gram260_leftRows.map Grid.ofRows
private theorem box30328_25_gram260_left_eq : splitChild? row30328Orientation.signs box30328_25_gram260_run0 0 0 0 5 (129203739988456) false = box30328_25_gram260_left := by decide +kernel

private def box30328_25_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram260_run0 0 0 0 5 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram260_right : Option (Grid 12) := box30328_25_gram260_rightRows.map Grid.ofRows
private theorem box30328_25_gram260_right_eq : splitChild? row30328Orientation.signs box30328_25_gram260_run0 0 0 0 5 (129203739988456) true = box30328_25_gram260_right := by decide +kernel

private def box30328_25_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram260_left.bind (run row30328Orientation.signs 8 0x53b765b065a0b370a072b052a0517250))).map Grid.toRows)
private def box30328_25_gram261_run0 : Option (Grid 12) := box30328_25_gram261_run0Rows.map Grid.ofRows
private theorem box30328_25_gram261_run0_eq : (box30328_25_gram260_left.bind (run row30328Orientation.signs 8 0x53b765b065a0b370a072b052a0517250)) = box30328_25_gram261_run0 := by decide +kernel

private theorem box30328_25_gram261_run : box30328_25_gram260_left.bind (run row30328Orientation.signs 8 0x53b765b065a0b370a072b052a0517250) = box30328_25_gram261_run0 :=
  box30328_25_gram261_run0_eq

private def box30328_25_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram261_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram261_left : Option (Grid 12) := box30328_25_gram261_leftRows.map Grid.ofRows
private theorem box30328_25_gram261_left_eq : splitChild? row30328Orientation.signs box30328_25_gram261_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram261_left := by decide +kernel

private def box30328_25_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram261_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram261_right : Option (Grid 12) := box30328_25_gram261_rightRows.map Grid.ofRows
private theorem box30328_25_gram261_right_eq : splitChild? row30328Orientation.signs box30328_25_gram261_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram261_right := by decide +kernel

private def box30328_25_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram261_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram262_run0 : Option (Grid 12) := box30328_25_gram262_run0Rows.map Grid.ofRows
private theorem box30328_25_gram262_run0_eq : (box30328_25_gram261_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram262_run0 := by decide +kernel

private theorem box30328_25_gram262_run : box30328_25_gram261_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram262_run0 :=
  box30328_25_gram262_run0_eq

def box30328_25_gram262 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram262_checked : box30328_25_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram262_run (by decide +kernel)

private def box30328_25_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram261_right.bind (run row30328Orientation.signs 29 0x706360526370763063b8658386536370652063b86073865363b8865386a0637063b88073a85387536052a6b0865053b7ba758073875365725370))).map Grid.toRows)
private def box30328_25_gram263_run0 : Option (Grid 12) := box30328_25_gram263_run0Rows.map Grid.ofRows
private theorem box30328_25_gram263_run0_eq : (box30328_25_gram261_right.bind (run row30328Orientation.signs 29 0x706360526370763063b8658386536370652063b86073865363b8865386a0637063b88073a85387536052a6b0865053b7ba758073875365725370)) = box30328_25_gram263_run0 := by decide +kernel

private theorem box30328_25_gram263_run : box30328_25_gram261_right.bind (run row30328Orientation.signs 29 0x706360526370763063b8658386536370652063b86073865363b8865386a0637063b88073a85387536052a6b0865053b7ba758073875365725370) = box30328_25_gram263_run0 :=
  box30328_25_gram263_run0_eq

def box30328_25_gram263 : Tree 12 := .close 29 0x706360526370763063b8658386536370652063b86073865363b8865386a0637063b88073a85387536052a6b0865053b7ba758073875365725370
private theorem box30328_25_gram263_checked : box30328_25_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram263_run (by decide +kernel)

def box30328_25_gram261 : Tree 12 := .split 8 0x53b765b065a0b370a072b052a0517250 5 7 (-198336643183669) box30328_25_gram262 box30328_25_gram263
private theorem box30328_25_gram261_checked : box30328_25_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram260_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram261_run box30328_25_gram261_left_eq box30328_25_gram261_right_eq box30328_25_gram262_checked box30328_25_gram263_checked

private def box30328_25_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram260_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram264_run0 : Option (Grid 12) := box30328_25_gram264_run0Rows.map Grid.ofRows
private theorem box30328_25_gram264_run0_eq : (box30328_25_gram260_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram264_run0 := by decide +kernel

private theorem box30328_25_gram264_run : box30328_25_gram260_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram264_run0 :=
  box30328_25_gram264_run0_eq

def box30328_25_gram264 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram264_checked : box30328_25_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram264_run (by decide +kernel)

def box30328_25_gram260 : Tree 12 := .split 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a76572a372a072327072507230 0 5 (129203739988456) box30328_25_gram261 box30328_25_gram264
private theorem box30328_25_gram260_checked : box30328_25_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram246_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram260_run box30328_25_gram260_left_eq box30328_25_gram260_right_eq box30328_25_gram261_checked box30328_25_gram264_checked

def box30328_25_gram246 : Tree 12 := .split 7 0xa8b5a1b5b2a5ba75637232707250 0 7 (106521794291261) box30328_25_gram247 box30328_25_gram260
theorem box30328_25_gram246_checked : box30328_25_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram246_run box30328_25_gram246_left_eq box30328_25_gram246_right_eq box30328_25_gram247_checked box30328_25_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
