module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram243_left.bind (run row30328Orientation.signs 7 0x71b072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram244_run0 : Option (Grid 12) := box30328_27_gram244_run0Rows.map Grid.ofRows
private theorem box30328_27_gram244_run0_eq : (box30328_27_gram243_left.bind (run row30328Orientation.signs 7 0x71b072a0a0b5b0a5b052a0512150)) = box30328_27_gram244_run0 := by decide +kernel

private theorem box30328_27_gram244_run : box30328_27_gram243_left.bind (run row30328Orientation.signs 7 0x71b072a0a0b5b0a5b052a0512150) = box30328_27_gram244_run0 :=
  box30328_27_gram244_run0_eq

private def box30328_27_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram244_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram244_left : Option (Grid 12) := box30328_27_gram244_leftRows.map Grid.ofRows
private theorem box30328_27_gram244_left_eq : splitChild? row30328Orientation.signs box30328_27_gram244_run0 0 0 0 7 (84708178831131) false = box30328_27_gram244_left := by decide +kernel

private def box30328_27_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram244_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram244_right : Option (Grid 12) := box30328_27_gram244_rightRows.map Grid.ofRows
private theorem box30328_27_gram244_right_eq : splitChild? row30328Orientation.signs box30328_27_gram244_run0 0 0 0 7 (84708178831131) true = box30328_27_gram244_right := by decide +kernel

private def box30328_27_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram244_left.bind (run row30328Orientation.signs 24 0xa85343b853b7b370a370a8b5a672b3a0ba70a372a0726072b071a05132707120721072b571a5a172b052b27171207210))).map Grid.toRows)
private def box30328_27_gram245_run0 : Option (Grid 12) := box30328_27_gram245_run0Rows.map Grid.ofRows
private theorem box30328_27_gram245_run0_eq : (box30328_27_gram244_left.bind (run row30328Orientation.signs 24 0xa85343b853b7b370a370a8b5a672b3a0ba70a372a0726072b071a05132707120721072b571a5a172b052b27171207210)) = box30328_27_gram245_run0 := by decide +kernel

private theorem box30328_27_gram245_run : box30328_27_gram244_left.bind (run row30328Orientation.signs 24 0xa85343b853b7b370a370a8b5a672b3a0ba70a372a0726072b071a05132707120721072b571a5a172b052b27171207210) = box30328_27_gram245_run0 :=
  box30328_27_gram245_run0_eq

private def box30328_27_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram245_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram245_left : Option (Grid 12) := box30328_27_gram245_leftRows.map Grid.ofRows
private theorem box30328_27_gram245_left_eq : splitChild? row30328Orientation.signs box30328_27_gram245_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram245_left := by decide +kernel

private def box30328_27_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram245_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram245_right : Option (Grid 12) := box30328_27_gram245_rightRows.map Grid.ofRows
private theorem box30328_27_gram245_right_eq : splitChild? row30328Orientation.signs box30328_27_gram245_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram245_right := by decide +kernel

private def box30328_27_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram245_left.bind (run row30328Orientation.signs 32 0x63b882b686728052873282b68672873282b686728732825382b6865343b853b763a26572a3726372a072a6b065b072a0b370b250b4104210321086baa853a0726072b0714031a6b0317071207210a3b753b731b772b571a5ba75))).map Grid.toRows)
private def box30328_27_gram246_run0 : Option (Grid 12) := box30328_27_gram246_run0Rows.map Grid.ofRows
private theorem box30328_27_gram246_run0_eq : (box30328_27_gram245_left.bind (run row30328Orientation.signs 32 0x63b882b686728052873282b68672873282b686728732825382b6865343b853b763a26572a3726372a072a6b065b072a0b370b250b4104210321086baa853a0726072b0714031a6b0317071207210a3b753b731b772b571a5ba75)) = box30328_27_gram246_run0 := by decide +kernel

private def box30328_27_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram246_run0.bind (run row30328Orientation.signs 13 0x63b882b686728052873282b68672873282b686728732825382b6))).map Grid.toRows)
private def box30328_27_gram246_run32 : Option (Grid 12) := box30328_27_gram246_run32Rows.map Grid.ofRows
private theorem box30328_27_gram246_run32_eq : (box30328_27_gram246_run0.bind (run row30328Orientation.signs 13 0x63b882b686728052873282b68672873282b686728732825382b6)) = box30328_27_gram246_run32 := by decide +kernel

private theorem box30328_27_gram246_run : box30328_27_gram245_left.bind (run row30328Orientation.signs 45 0x63b882b686728052873282b68672873282b686728732825382b6865343b853b763a26572a3726372a072a6b065b072a0b370b250b4104210321086baa853a0726072b0714031a6b0317071207210a3b753b731b772b571a5ba75) = box30328_27_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x63b882b686728052873282b68672873282b686728732825382b6865343b853b763a26572a3726372a072a6b065b072a0b370b250b4104210321086baa853a0726072b0714031a6b0317071207210a3b753b731b772b571a5ba75 box30328_27_gram246_run0_eq (box30328_27_gram246_run32_eq)

private def box30328_27_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram246_run32 0 0 0 5 (124242844696180) false).map Grid.toRows)
private def box30328_27_gram246_left : Option (Grid 12) := box30328_27_gram246_leftRows.map Grid.ofRows
private theorem box30328_27_gram246_left_eq : splitChild? row30328Orientation.signs box30328_27_gram246_run32 0 0 0 5 (124242844696180) false = box30328_27_gram246_left := by decide +kernel

private def box30328_27_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram246_run32 0 0 0 5 (124242844696180) true).map Grid.toRows)
private def box30328_27_gram246_right : Option (Grid 12) := box30328_27_gram246_rightRows.map Grid.ofRows
private theorem box30328_27_gram246_right_eq : splitChild? row30328Orientation.signs box30328_27_gram246_run32 0 0 0 5 (124242844696180) true = box30328_27_gram246_right := by decide +kernel

private def box30328_27_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram246_left.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372643242714361748064a963b8827674838653a2538253a4824382a37263726172a83287326532a43274b1427142314031a6b0a850a250712031207210321082b6748380738672b05280528732a05187b02150))).map Grid.toRows)
private def box30328_27_gram247_run0 : Option (Grid 12) := box30328_27_gram247_run0Rows.map Grid.ofRows
private theorem box30328_27_gram247_run0_eq : (box30328_27_gram246_left.bind (run row30328Orientation.signs 32 0x42a34263a2535382a372643242714361748064a963b8827674838653a2538253a4824382a37263726172a83287326532a43274b1427142314031a6b0a850a250712031207210321082b6748380738672b05280528732a05187b02150)) = box30328_27_gram247_run0 := by decide +kernel

private def box30328_27_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram247_run0.bind (run row30328Orientation.signs 14 0x42a34263a2535382a372643242714361748064a963b8827674838653))).map Grid.toRows)
private def box30328_27_gram247_run32 : Option (Grid 12) := box30328_27_gram247_run32Rows.map Grid.ofRows
private theorem box30328_27_gram247_run32_eq : (box30328_27_gram247_run0.bind (run row30328Orientation.signs 14 0x42a34263a2535382a372643242714361748064a963b8827674838653)) = box30328_27_gram247_run32 := by decide +kernel

private theorem box30328_27_gram247_run : box30328_27_gram246_left.bind (run row30328Orientation.signs 46 0x42a34263a2535382a372643242714361748064a963b8827674838653a2538253a4824382a37263726172a83287326532a43274b1427142314031a6b0a850a250712031207210321082b6748380738672b05280528732a05187b02150) = box30328_27_gram247_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x42a34263a2535382a372643242714361748064a963b8827674838653a2538253a4824382a37263726172a83287326532a43274b1427142314031a6b0a850a250712031207210321082b6748380738672b05280528732a05187b02150 box30328_27_gram247_run0_eq (box30328_27_gram247_run32_eq)

def box30328_27_gram247 : Tree 12 := .close 46 0x42a34263a2535382a372643242714361748064a963b8827674838653a2538253a4824382a37263726172a83287326532a43274b1427142314031a6b0a850a250712031207210321082b6748380738672b05280528732a05187b02150
private theorem box30328_27_gram247_checked : box30328_27_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram246_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram247_run (by decide +kernel)

private def box30328_27_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram246_right.bind (run row30328Orientation.signs 32 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8a253a48243828672a37263726172a0726072a8328732a4324271b071a6b0a85071207210321082b674838653a2538253b05280526532a0514231315021505310))).map Grid.toRows)
private def box30328_27_gram248_run0 : Option (Grid 12) := box30328_27_gram248_run0Rows.map Grid.ofRows
private theorem box30328_27_gram248_run0_eq : (box30328_27_gram246_right.bind (run row30328Orientation.signs 32 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8a253a48243828672a37263726172a0726072a8328732a4324271b071a6b0a85071207210321082b674838653a2538253b05280526532a0514231315021505310)) = box30328_27_gram248_run0 := by decide +kernel

private def box30328_27_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram248_run0.bind (run row30328Orientation.signs 15 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8))).map Grid.toRows)
private def box30328_27_gram248_run32 : Option (Grid 12) := box30328_27_gram248_run32Rows.map Grid.ofRows
private theorem box30328_27_gram248_run32_eq : (box30328_27_gram248_run0.bind (run row30328Orientation.signs 15 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8)) = box30328_27_gram248_run32 := by decide +kernel

private theorem box30328_27_gram248_run : box30328_27_gram246_right.bind (run row30328Orientation.signs 47 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8a253a48243828672a37263726172a0726072a8328732a4324271b071a6b0a85071207210321082b674838653a2538253b05280526532a0514231315021505310) = box30328_27_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8a253a48243828672a37263726172a0726072a8328732a4324271b071a6b0a85071207210321082b674838653a2538253b05280526532a0514231315021505310 box30328_27_gram248_run0_eq (box30328_27_gram248_run32_eq)

def box30328_27_gram248 : Tree 12 := .close 47 0x764164a974a5746354636532a432643254a143616431a6b0a15064a963b8a253a48243828672a37263726172a0726072a8328732a4324271b071a6b0a85071207210321082b674838653a2538253b05280526532a0514231315021505310
private theorem box30328_27_gram248_checked : box30328_27_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram246_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram248_run (by decide +kernel)

def box30328_27_gram246 : Tree 12 := .split 45 0x63b882b686728052873282b68672873282b686728732825382b6865343b853b763a26572a3726372a072a6b065b072a0b370b250b4104210321086baa853a0726072b0714031a6b0317071207210a3b753b731b772b571a5ba75 0 5 (124242844696180) box30328_27_gram247 box30328_27_gram248
private theorem box30328_27_gram246_checked : box30328_27_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram246_run box30328_27_gram246_left_eq box30328_27_gram246_right_eq box30328_27_gram247_checked box30328_27_gram248_checked

private def box30328_27_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram245_right.bind (run row30328Orientation.signs 32 0x61a991849872917281728152873297a692a682768653a2538253a372637261728732a6b076b0321063b882b68653a67265726372a172a0726072b271b07165b03270b17031707120721086ba53b731b772b571a5ba75))).map Grid.toRows)
private def box30328_27_gram249_run0 : Option (Grid 12) := box30328_27_gram249_run0Rows.map Grid.ofRows
private theorem box30328_27_gram249_run0_eq : (box30328_27_gram245_right.bind (run row30328Orientation.signs 32 0x61a991849872917281728152873297a692a682768653a2538253a372637261728732a6b076b0321063b882b68653a67265726372a172a0726072b271b07165b03270b17031707120721086ba53b731b772b571a5ba75)) = box30328_27_gram249_run0 := by decide +kernel

private def box30328_27_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram249_run0.bind (run row30328Orientation.signs 11 0x61a991849872917281728152873297a692a682768653))).map Grid.toRows)
private def box30328_27_gram249_run32 : Option (Grid 12) := box30328_27_gram249_run32Rows.map Grid.ofRows
private theorem box30328_27_gram249_run32_eq : (box30328_27_gram249_run0.bind (run row30328Orientation.signs 11 0x61a991849872917281728152873297a692a682768653)) = box30328_27_gram249_run32 := by decide +kernel

private theorem box30328_27_gram249_run : box30328_27_gram245_right.bind (run row30328Orientation.signs 43 0x61a991849872917281728152873297a692a682768653a2538253a372637261728732a6b076b0321063b882b68653a67265726372a172a0726072b271b07165b03270b17031707120721086ba53b731b772b571a5ba75) = box30328_27_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a991849872917281728152873297a692a682768653a2538253a372637261728732a6b076b0321063b882b68653a67265726372a172a0726072b271b07165b03270b17031707120721086ba53b731b772b571a5ba75 box30328_27_gram249_run0_eq (box30328_27_gram249_run32_eq)

def box30328_27_gram249 : Tree 12 := .close 43 0x61a991849872917281728152873297a692a682768653a2538253a372637261728732a6b076b0321063b882b68653a67265726372a172a0726072b271b07165b03270b17031707120721086ba53b731b772b571a5ba75
private theorem box30328_27_gram249_checked : box30328_27_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram249_run (by decide +kernel)

def box30328_27_gram245 : Tree 12 := .split 24 0xa85343b853b7b370a370a8b5a672b3a0ba70a372a0726072b071a05132707120721072b571a5a172b052b27171207210 5 7 (-198838377856108) box30328_27_gram246 box30328_27_gram249
private theorem box30328_27_gram245_checked : box30328_27_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram245_run box30328_27_gram245_left_eq box30328_27_gram245_right_eq box30328_27_gram246_checked box30328_27_gram249_checked

private def box30328_27_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram244_right.bind (run row30328Orientation.signs 32 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b072a0a0b571a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b071a5a172b052b2717230))).map Grid.toRows)
private def box30328_27_gram250_run0 : Option (Grid 12) := box30328_27_gram250_run0Rows.map Grid.ofRows
private theorem box30328_27_gram250_run0_eq : (box30328_27_gram244_right.bind (run row30328Orientation.signs 32 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b072a0a0b571a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b071a5a172b052b2717230)) = box30328_27_gram250_run0 := by decide +kernel

private def box30328_27_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram250_run0.bind (run row30328Orientation.signs 32 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5))).map Grid.toRows)
private def box30328_27_gram250_run32 : Option (Grid 12) := box30328_27_gram250_run32Rows.map Grid.ofRows
private theorem box30328_27_gram250_run32_eq : (box30328_27_gram250_run0.bind (run row30328Orientation.signs 32 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5)) = box30328_27_gram250_run32 := by decide +kernel

private def box30328_27_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram250_run32.bind (run row30328Orientation.signs 10 0xa051a172b052b27171b072a072b5a0b571a5b073))).map Grid.toRows)
private def box30328_27_gram250_run64 : Option (Grid 12) := box30328_27_gram250_run64Rows.map Grid.ofRows
private theorem box30328_27_gram250_run64_eq : (box30328_27_gram250_run32.bind (run row30328Orientation.signs 10 0xa051a172b052b27171b072a072b5a0b571a5b073)) = box30328_27_gram250_run64 := by decide +kernel

private theorem box30328_27_gram250_run : box30328_27_gram244_right.bind (run row30328Orientation.signs 74 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b072a0a0b571a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b071a5a172b052b2717230) = box30328_27_gram250_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b072a0a0b571a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b071a5a172b052b2717230 box30328_27_gram250_run0_eq (run_from_eq row30328Orientation.signs 32 10 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5 box30328_27_gram250_run32_eq (box30328_27_gram250_run64_eq))

private def box30328_27_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram250_run64 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram250_left : Option (Grid 12) := box30328_27_gram250_leftRows.map Grid.ofRows
private theorem box30328_27_gram250_left_eq : splitChild? row30328Orientation.signs box30328_27_gram250_run64 0 0 5 7 (-198838377856108) false = box30328_27_gram250_left := by decide +kernel

private def box30328_27_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram250_run64 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram250_right : Option (Grid 12) := box30328_27_gram250_rightRows.map Grid.ofRows
private theorem box30328_27_gram250_right_eq : splitChild? row30328Orientation.signs box30328_27_gram250_run64 0 0 5 7 (-198838377856108) true = box30328_27_gram250_right := by decide +kernel

private def box30328_27_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram250_left.bind (run row30328Orientation.signs 8 0xb3a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram251_run0 : Option (Grid 12) := box30328_27_gram251_run0Rows.map Grid.ofRows
private theorem box30328_27_gram251_run0_eq : (box30328_27_gram250_left.bind (run row30328Orientation.signs 8 0xb3a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_27_gram251_run0 := by decide +kernel

private theorem box30328_27_gram251_run : box30328_27_gram250_left.bind (run row30328Orientation.signs 8 0xb3a0a370a8b572b5a0b571a5b0a5ba75) = box30328_27_gram251_run0 :=
  box30328_27_gram251_run0_eq

private def box30328_27_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram251_run0 0 0 0 7 (90355988240424) false).map Grid.toRows)
private def box30328_27_gram251_left : Option (Grid 12) := box30328_27_gram251_leftRows.map Grid.ofRows
private theorem box30328_27_gram251_left_eq : splitChild? row30328Orientation.signs box30328_27_gram251_run0 0 0 0 7 (90355988240424) false = box30328_27_gram251_left := by decide +kernel

private def box30328_27_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram251_run0 0 0 0 7 (90355988240424) true).map Grid.toRows)
private def box30328_27_gram251_right : Option (Grid 12) := box30328_27_gram251_rightRows.map Grid.ofRows
private theorem box30328_27_gram251_right_eq : splitChild? row30328Orientation.signs box30328_27_gram251_run0 0 0 0 7 (90355988240424) true = box30328_27_gram251_right := by decide +kernel

private def box30328_27_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram251_left.bind (run row30328Orientation.signs 28 0x63b843b865a286baa853a253a37263726072b071a6b071b072a082305310321053b780738753b370317053b731b7a0726072b07171b072a0))).map Grid.toRows)
private def box30328_27_gram252_run0 : Option (Grid 12) := box30328_27_gram252_run0Rows.map Grid.ofRows
private theorem box30328_27_gram252_run0_eq : (box30328_27_gram251_left.bind (run row30328Orientation.signs 28 0x63b843b865a286baa853a253a37263726072b071a6b071b072a082305310321053b780738753b370317053b731b7a0726072b07171b072a0)) = box30328_27_gram252_run0 := by decide +kernel

private theorem box30328_27_gram252_run : box30328_27_gram251_left.bind (run row30328Orientation.signs 28 0x63b843b865a286baa853a253a37263726072b071a6b071b072a082305310321053b780738753b370317053b731b7a0726072b07171b072a0) = box30328_27_gram252_run0 :=
  box30328_27_gram252_run0_eq

private def box30328_27_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram252_run0 0 0 0 5 (124242844696180) false).map Grid.toRows)
private def box30328_27_gram252_left : Option (Grid 12) := box30328_27_gram252_leftRows.map Grid.ofRows
private theorem box30328_27_gram252_left_eq : splitChild? row30328Orientation.signs box30328_27_gram252_run0 0 0 0 5 (124242844696180) false = box30328_27_gram252_left := by decide +kernel

private def box30328_27_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram252_run0 0 0 0 5 (124242844696180) true).map Grid.toRows)
private def box30328_27_gram252_right : Option (Grid 12) := box30328_27_gram252_rightRows.map Grid.ofRows
private theorem box30328_27_gram252_right_eq : splitChild? row30328Orientation.signs box30328_27_gram252_run0 0 0 0 5 (124242844696180) true = box30328_27_gram252_right := by decide +kernel

private def box30328_27_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram252_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a4328032427163b882b6748380738653a2538253a372637261728732653242314031b250a1507120312072104210321063b882b6a8538653a253825365b021505310))).map Grid.toRows)
private def box30328_27_gram253_run0 : Option (Grid 12) := box30328_27_gram253_run0Rows.map Grid.ofRows
private theorem box30328_27_gram253_run0_eq : (box30328_27_gram252_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a4328032427163b882b6748380738653a2538253a372637261728732653242314031b250a1507120312072104210321063b882b6a8538653a253825365b021505310)) = box30328_27_gram253_run0 := by decide +kernel

private def box30328_27_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram253_run0.bind (run row30328Orientation.signs 27 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a432))).map Grid.toRows)
private def box30328_27_gram253_run32 : Option (Grid 12) := box30328_27_gram253_run32Rows.map Grid.ofRows
private theorem box30328_27_gram253_run32_eq : (box30328_27_gram253_run0.bind (run row30328Orientation.signs 27 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a432)) = box30328_27_gram253_run32 := by decide +kernel

private theorem box30328_27_gram253_run : box30328_27_gram252_left.bind (run row30328Orientation.signs 59 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a4328032427163b882b6748380738653a2538253a372637261728732653242314031b250a1507120312072104210321063b882b6a8538653a253825365b021505310) = box30328_27_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a4328032427163b882b6748380738653a2538253a372637261728732653242314031b250a1507120312072104210321063b882b6a8538653a253825365b021505310 box30328_27_gram253_run0_eq (box30328_27_gram253_run32_eq)

def box30328_27_gram253 : Tree 12 := .close 59 0x21a5a28442a34263a2535382a832a4326432427143616431748064a963b8827687657483a48243828672a372a8328732a6326532a4328032427163b882b6748380738653a2538253a372637261728732653242314031b250a1507120312072104210321063b882b6a8538653a253825365b021505310
private theorem box30328_27_gram253_checked : box30328_27_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram253_run (by decide +kernel)

private def box30328_27_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram252_right.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b674838653a2538253a372637287326532a6b0b370b250321063b882b6a0b5b0a5a8538653a25382536372a17261726072b0524251a05165b07250715021505310))).map Grid.toRows)
private def box30328_27_gram254_run0 : Option (Grid 12) := box30328_27_gram254_run0Rows.map Grid.ofRows
private theorem box30328_27_gram254_run0_eq : (box30328_27_gram252_right.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b674838653a2538253a372637287326532a6b0b370b250321063b882b6a0b5b0a5a8538653a25382536372a17261726072b0524251a05165b07250715021505310)) = box30328_27_gram254_run0 := by decide +kernel

private def box30328_27_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram254_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b6))).map Grid.toRows)
private def box30328_27_gram254_run32 : Option (Grid 12) := box30328_27_gram254_run32Rows.map Grid.ofRows
private theorem box30328_27_gram254_run32_eq : (box30328_27_gram254_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b6)) = box30328_27_gram254_run32 := by decide +kernel

private def box30328_27_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram254_run32.bind (run row30328Orientation.signs 3 0x21a5a28442a3))).map Grid.toRows)
private def box30328_27_gram254_run64 : Option (Grid 12) := box30328_27_gram254_run64Rows.map Grid.ofRows
private theorem box30328_27_gram254_run64_eq : (box30328_27_gram254_run32.bind (run row30328Orientation.signs 3 0x21a5a28442a3)) = box30328_27_gram254_run64 := by decide +kernel

private theorem box30328_27_gram254_run : box30328_27_gram252_right.bind (run row30328Orientation.signs 67 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b674838653a2538253a372637287326532a6b0b370b250321063b882b6a0b5b0a5a8538653a25382536372a17261726072b0524251a05165b07250715021505310) = box30328_27_gram254_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b674838653a2538253a372637287326532a6b0b370b250321063b882b6a0b5b0a5a8538653a25382536372a17261726072b0524251a05165b07250715021505310 box30328_27_gram254_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b6 box30328_27_gram254_run32_eq (box30328_27_gram254_run64_eq))

def box30328_27_gram254 : Tree 12 := .close 67 0x21a5a28442a34263a832a4326432427143617480a850873064a963b882767483807387538653a253a4824382a3728052a83287326532a432427142314031315063b853b782b674838653a2538253a372637287326532a6b0b370b250321063b882b6a0b5b0a5a8538653a25382536372a17261726072b0524251a05165b07250715021505310
private theorem box30328_27_gram254_checked : box30328_27_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram252_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram254_run (by decide +kernel)

def box30328_27_gram252 : Tree 12 := .split 28 0x63b843b865a286baa853a253a37263726072b071a6b071b072a082305310321053b780738753b370317053b731b7a0726072b07171b072a0 0 5 (124242844696180) box30328_27_gram253 box30328_27_gram254
private theorem box30328_27_gram252_checked : box30328_27_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram252_run box30328_27_gram252_left_eq box30328_27_gram252_right_eq box30328_27_gram253_checked box30328_27_gram254_checked

private def box30328_27_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram251_right.bind (run row30328Orientation.signs 16 0x63b886ba43b8a8538253a3728230321080738753317053b731b7b37071507230))).map Grid.toRows)
private def box30328_27_gram255_run0 : Option (Grid 12) := box30328_27_gram255_run0Rows.map Grid.ofRows
private theorem box30328_27_gram255_run0_eq : (box30328_27_gram251_right.bind (run row30328Orientation.signs 16 0x63b886ba43b8a8538253a3728230321080738753317053b731b7b37071507230)) = box30328_27_gram255_run0 := by decide +kernel

private theorem box30328_27_gram255_run : box30328_27_gram251_right.bind (run row30328Orientation.signs 16 0x63b886ba43b8a8538253a3728230321080738753317053b731b7b37071507230) = box30328_27_gram255_run0 :=
  box30328_27_gram255_run0_eq

private def box30328_27_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram255_run0 0 0 0 5 (124242844696180) false).map Grid.toRows)
private def box30328_27_gram255_left : Option (Grid 12) := box30328_27_gram255_leftRows.map Grid.ofRows
private theorem box30328_27_gram255_left_eq : splitChild? row30328Orientation.signs box30328_27_gram255_run0 0 0 0 5 (124242844696180) false = box30328_27_gram255_left := by decide +kernel

private def box30328_27_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram255_run0 0 0 0 5 (124242844696180) true).map Grid.toRows)
private def box30328_27_gram255_right : Option (Grid 12) := box30328_27_gram255_rightRows.map Grid.ofRows
private theorem box30328_27_gram255_right_eq : splitChild? row30328Orientation.signs box30328_27_gram255_run0 0 0 0 5 (124242844696180) true = box30328_27_gram255_right := by decide +kernel

private def box30328_27_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram255_left.bind (run row30328Orientation.signs 32 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a25382538672a372873253b782b68653a2538253637265b086a0b370b2503120b41042103210b0a58073a853a672a37261726072b0528732a05140315370725071502150))).map Grid.toRows)
private def box30328_27_gram256_run0 : Option (Grid 12) := box30328_27_gram256_run0Rows.map Grid.ofRows
private theorem box30328_27_gram256_run0_eq : (box30328_27_gram255_left.bind (run row30328Orientation.signs 32 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a25382538672a372873253b782b68653a2538253637265b086a0b370b2503120b41042103210b0a58073a853a672a37261726072b0528732a05140315370725071502150)) = box30328_27_gram256_run0 := by decide +kernel

private def box30328_27_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram256_run0.bind (run row30328Orientation.signs 32 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a2538253))).map Grid.toRows)
private def box30328_27_gram256_run32 : Option (Grid 12) := box30328_27_gram256_run32Rows.map Grid.ofRows
private theorem box30328_27_gram256_run32_eq : (box30328_27_gram256_run0.bind (run row30328Orientation.signs 32 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a2538253)) = box30328_27_gram256_run32 := by decide +kernel

private def box30328_27_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram256_run32.bind (run row30328Orientation.signs 11 0xa4324361315064a963b842638653a25353824382a632))).map Grid.toRows)
private def box30328_27_gram256_run64 : Option (Grid 12) := box30328_27_gram256_run64Rows.map Grid.ofRows
private theorem box30328_27_gram256_run64_eq : (box30328_27_gram256_run32.bind (run row30328Orientation.signs 11 0xa4324361315064a963b842638653a25353824382a632)) = box30328_27_gram256_run64 := by decide +kernel

private theorem box30328_27_gram256_run : box30328_27_gram255_left.bind (run row30328Orientation.signs 75 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a25382538672a372873253b782b68653a2538253637265b086a0b370b2503120b41042103210b0a58073a853a672a37261726072b0528732a05140315370725071502150) = box30328_27_gram256_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a25382538672a372873253b782b68653a2538253637265b086a0b370b2503120b41042103210b0a58073a853a672a37261726072b0528732a05140315370725071502150 box30328_27_gram256_run0_eq (run_from_eq row30328Orientation.signs 32 11 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a2538253 box30328_27_gram256_run32_eq (box30328_27_gram256_run64_eq))

def box30328_27_gram256 : Tree 12 := .close 75 0xa4324361315064a963b842638653a25353824382a63285326532a4326432427164314231748064a963b86587827674838073a48243828672a3728052a8328732a632a43242714231403163b843b882b67483a25382538672a372873253b782b68653a2538253637265b086a0b370b2503120b41042103210b0a58073a853a672a37261726072b0528732a05140315370725071502150
private theorem box30328_27_gram256_checked : box30328_27_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram256_run (by decide +kernel)

private def box30328_27_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram255_right.bind (run row30328Orientation.signs 32 0xa432427174614361634164a96385a253a4827482a832873285326532427164314231a6b07410321063b882b6b075a85387538653a253825365b26572a372637261726072b2714251403153703170725071502150))).map Grid.toRows)
private def box30328_27_gram257_run0 : Option (Grid 12) := box30328_27_gram257_run0Rows.map Grid.ofRows
private theorem box30328_27_gram257_run0_eq : (box30328_27_gram255_right.bind (run row30328Orientation.signs 32 0xa432427174614361634164a96385a253a4827482a832873285326532427164314231a6b07410321063b882b6b075a85387538653a253825365b26572a372637261726072b2714251403153703170725071502150)) = box30328_27_gram257_run0 := by decide +kernel

private def box30328_27_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram257_run0.bind (run row30328Orientation.signs 10 0xa432427174614361634164a96385a253a4827482))).map Grid.toRows)
private def box30328_27_gram257_run32 : Option (Grid 12) := box30328_27_gram257_run32Rows.map Grid.ofRows
private theorem box30328_27_gram257_run32_eq : (box30328_27_gram257_run0.bind (run row30328Orientation.signs 10 0xa432427174614361634164a96385a253a4827482)) = box30328_27_gram257_run32 := by decide +kernel

private theorem box30328_27_gram257_run : box30328_27_gram255_right.bind (run row30328Orientation.signs 42 0xa432427174614361634164a96385a253a4827482a832873285326532427164314231a6b07410321063b882b6b075a85387538653a253825365b26572a372637261726072b2714251403153703170725071502150) = box30328_27_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa432427174614361634164a96385a253a4827482a832873285326532427164314231a6b07410321063b882b6b075a85387538653a253825365b26572a372637261726072b2714251403153703170725071502150 box30328_27_gram257_run0_eq (box30328_27_gram257_run32_eq)

def box30328_27_gram257 : Tree 12 := .close 42 0xa432427174614361634164a96385a253a4827482a832873285326532427164314231a6b07410321063b882b6b075a85387538653a253825365b26572a372637261726072b2714251403153703170725071502150
private theorem box30328_27_gram257_checked : box30328_27_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram257_run (by decide +kernel)

def box30328_27_gram255 : Tree 12 := .split 16 0x63b886ba43b8a8538253a3728230321080738753317053b731b7b37071507230 0 5 (124242844696180) box30328_27_gram256 box30328_27_gram257
private theorem box30328_27_gram255_checked : box30328_27_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram251_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram255_run box30328_27_gram255_left_eq box30328_27_gram255_right_eq box30328_27_gram256_checked box30328_27_gram257_checked

def box30328_27_gram251 : Tree 12 := .split 8 0xb3a0a370a8b572b5a0b571a5b0a5ba75 0 7 (90355988240424) box30328_27_gram252 box30328_27_gram255
private theorem box30328_27_gram251_checked : box30328_27_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram251_run box30328_27_gram251_left_eq box30328_27_gram251_right_eq box30328_27_gram252_checked box30328_27_gram255_checked

private def box30328_27_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram250_right.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a2538253a372637240318230321043b853b780738753a6b065b0b370317053b731b7a072607274b1b071b3a0a37071207210a8b572b5a0b571a5b0a5ba75b27171b0))).map Grid.toRows)
private def box30328_27_gram258_run0 : Option (Grid 12) := box30328_27_gram258_run0Rows.map Grid.ofRows
private theorem box30328_27_gram258_run0_eq : (box30328_27_gram250_right.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a2538253a372637240318230321043b853b780738753a6b065b0b370317053b731b7a072607274b1b071b3a0a37071207210a8b572b5a0b571a5b0a5ba75b27171b0)) = box30328_27_gram258_run0 := by decide +kernel

private def box30328_27_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram258_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a253))).map Grid.toRows)
private def box30328_27_gram258_run32 : Option (Grid 12) := box30328_27_gram258_run32Rows.map Grid.ofRows
private theorem box30328_27_gram258_run32_eq : (box30328_27_gram258_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a253)) = box30328_27_gram258_run32 := by decide +kernel

private def box30328_27_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram258_run32.bind (run row30328Orientation.signs 29 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482))).map Grid.toRows)
private def box30328_27_gram258_run64 : Option (Grid 12) := box30328_27_gram258_run64Rows.map Grid.ofRows
private theorem box30328_27_gram258_run64_eq : (box30328_27_gram258_run32.bind (run row30328Orientation.signs 29 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482)) = box30328_27_gram258_run64 := by decide +kernel

private theorem box30328_27_gram258_run : box30328_27_gram250_right.bind (run row30328Orientation.signs 93 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a2538253a372637240318230321043b853b780738753a6b065b0b370317053b731b7a072607274b1b071b3a0a37071207210a8b572b5a0b571a5b0a5ba75b27171b0) = box30328_27_gram258_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a2538253a372637240318230321043b853b780738753a6b065b0b370317053b731b7a072607274b1b071b3a0a37071207210a8b572b5a0b571a5b0a5ba75b27171b0 box30328_27_gram258_run0_eq (run_from_eq row30328Orientation.signs 32 29 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a253 box30328_27_gram258_run32_eq (box30328_27_gram258_run64_eq))

def box30328_27_gram258 : Tree 12 := .close 93 0xa28442a34263a853a25343a2a48253824382a3726372a83276328532427164317480a850315064a963b882767685807372638653a2538253a482538261728052a8328732a63285326532a4324271403163b843b86587827687657483a2538672a3728732653263b882b6865363b84231b410421086baa853a2538253a372637240318230321043b853b780738753a6b065b0b370317053b731b7a072607274b1b071b3a0a37071207210a8b572b5a0b571a5b0a5ba75b27171b0
private theorem box30328_27_gram258_checked : box30328_27_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram258_run (by decide +kernel)

def box30328_27_gram250 : Tree 12 := .split 74 0xa051a172b052b27171b072a072b5a0b571a5b073a172b052b271a05171b0b3a072a072b5a0b571a5b073a172b052b271a05171b0b3a072a0a370312072b5a0b571a5b0a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b072a0a0b571a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052b271a05171b071a5a172b052b2717230 5 7 (-198838377856108) box30328_27_gram251 box30328_27_gram258
private theorem box30328_27_gram250_checked : box30328_27_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram250_run box30328_27_gram250_left_eq box30328_27_gram250_right_eq box30328_27_gram251_checked box30328_27_gram258_checked

def box30328_27_gram244 : Tree 12 := .split 7 0x71b072a0a0b5b0a5b052a0512150 0 7 (84708178831131) box30328_27_gram245 box30328_27_gram250
theorem box30328_27_gram244_checked : box30328_27_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram243_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram244_run box30328_27_gram244_left_eq box30328_27_gram244_right_eq box30328_27_gram245_checked box30328_27_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
