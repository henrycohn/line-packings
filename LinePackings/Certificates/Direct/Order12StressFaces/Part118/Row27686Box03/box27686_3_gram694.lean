module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram654_right.bind (run row27686Orientation.signs 30 0x21732130321021732130321021732130321021733210217332a09230213075a3a273327070a2a072a3715371a931a031703171a5a17575a3a273a371))).map Grid.toRows)
private def box27686_3_gram694_run0 : Option (Grid 12) := box27686_3_gram694_run0Rows.map Grid.ofRows
private theorem box27686_3_gram694_run0_eq : (box27686_3_gram654_right.bind (run row27686Orientation.signs 30 0x21732130321021732130321021732130321021733210217332a09230213075a3a273327070a2a072a3715371a931a031703171a5a17575a3a273a371)) = box27686_3_gram694_run0 := by decide +kernel

private theorem box27686_3_gram694_run : box27686_3_gram654_right.bind (run row27686Orientation.signs 30 0x21732130321021732130321021732130321021733210217332a09230213075a3a273327070a2a072a3715371a931a031703171a5a17575a3a273a371) = box27686_3_gram694_run0 :=
  box27686_3_gram694_run0_eq

private def box27686_3_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram694_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram694_left : Option (Grid 12) := box27686_3_gram694_leftRows.map Grid.ofRows
private theorem box27686_3_gram694_left_eq : splitChild? row27686Orientation.signs box27686_3_gram694_run0 0 0 3 7 (34890056494875) false = box27686_3_gram694_left := by decide +kernel

private def box27686_3_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram694_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram694_right : Option (Grid 12) := box27686_3_gram694_rightRows.map Grid.ofRows
private theorem box27686_3_gram694_right_eq : splitChild? row27686Orientation.signs box27686_3_gram694_run0 0 0 3 7 (34890056494875) true = box27686_3_gram694_right := by decide +kernel

private def box27686_3_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram694_left.bind (run row27686Orientation.signs 32 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a3715371703176212130321061a5a67587a375a371a32173a6537653635254a1a471a37121303210a17575a371a352732173a371537121306320321075a371a321736072a371537121303210))).map Grid.toRows)
private def box27686_3_gram695_run0 : Option (Grid 12) := box27686_3_gram695_run0Rows.map Grid.ofRows
private theorem box27686_3_gram695_run0_eq : (box27686_3_gram694_left.bind (run row27686Orientation.signs 32 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a3715371703176212130321061a5a67587a375a371a32173a6537653635254a1a471a37121303210a17575a371a352732173a371537121306320321075a371a321736072a371537121303210)) = box27686_3_gram695_run0 := by decide +kernel

private def box27686_3_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram695_run0.bind (run row27686Orientation.signs 32 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a37153717031762121303210))).map Grid.toRows)
private def box27686_3_gram695_run32 : Option (Grid 12) := box27686_3_gram695_run32Rows.map Grid.ofRows
private theorem box27686_3_gram695_run32_eq : (box27686_3_gram695_run0.bind (run row27686Orientation.signs 32 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a37153717031762121303210)) = box27686_3_gram695_run32 := by decide +kernel

private def box27686_3_gram695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram695_run32.bind (run row27686Orientation.signs 3 0x6475617554a1))).map Grid.toRows)
private def box27686_3_gram695_run64 : Option (Grid 12) := box27686_3_gram695_run64Rows.map Grid.ofRows
private theorem box27686_3_gram695_run64_eq : (box27686_3_gram695_run32.bind (run row27686Orientation.signs 3 0x6475617554a1)) = box27686_3_gram695_run64 := by decide +kernel

private theorem box27686_3_gram695_run : box27686_3_gram694_left.bind (run row27686Orientation.signs 67 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a3715371703176212130321061a5a67587a375a371a32173a6537653635254a1a471a37121303210a17575a371a352732173a371537121306320321075a371a321736072a371537121303210) = box27686_3_gram695_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a3715371703176212130321061a5a67587a375a371a32173a6537653635254a1a471a37121303210a17575a371a352732173a371537121306320321075a371a321736072a371537121303210 box27686_3_gram695_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a37153717031762121303210 box27686_3_gram695_run32_eq (box27686_3_gram695_run64_eq))

private def box27686_3_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram695_run64 0 0 1 7 (-45060990980884) false).map Grid.toRows)
private def box27686_3_gram695_left : Option (Grid 12) := box27686_3_gram695_leftRows.map Grid.ofRows
private theorem box27686_3_gram695_left_eq : splitChild? row27686Orientation.signs box27686_3_gram695_run64 0 0 1 7 (-45060990980884) false = box27686_3_gram695_left := by decide +kernel

private def box27686_3_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram695_run64 0 0 1 7 (-45060990980884) true).map Grid.toRows)
private def box27686_3_gram695_right : Option (Grid 12) := box27686_3_gram695_rightRows.map Grid.ofRows
private theorem box27686_3_gram695_right_eq : splitChild? row27686Orientation.signs box27686_3_gram695_run64 0 0 1 7 (-45060990980884) true = box27686_3_gram695_right := by decide +kernel

private def box27686_3_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram695_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a03150314031862176216021a9409840914084a743a742a7617597a387a375a392a390a380a3a273827380739143a072a13287a182a1a471a3715371437170317621a940))).map Grid.toRows)
private def box27686_3_gram696_run0 : Option (Grid 12) := box27686_3_gram696_run0Rows.map Grid.ofRows
private theorem box27686_3_gram696_run0_eq : (box27686_3_gram695_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a03150314031862176216021a9409840914084a743a742a7617597a387a375a392a390a380a3a273827380739143a072a13287a182a1a471a3715371437170317621a940)) = box27686_3_gram696_run0 := by decide +kernel

private def box27686_3_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram696_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a0315031))).map Grid.toRows)
private def box27686_3_gram696_run32 : Option (Grid 12) := box27686_3_gram696_run32Rows.map Grid.ofRows
private theorem box27686_3_gram696_run32_eq : (box27686_3_gram696_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a0315031)) = box27686_3_gram696_run32 := by decide +kernel

private def box27686_3_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram696_run32.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b661a5609490a3))).map Grid.toRows)
private def box27686_3_gram696_run64 : Option (Grid 12) := box27686_3_gram696_run64Rows.map Grid.ofRows
private theorem box27686_3_gram696_run64_eq : (box27686_3_gram696_run32.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b661a5609490a3)) = box27686_3_gram696_run64 := by decide +kernel

private theorem box27686_3_gram696_run : box27686_3_gram695_left.bind (run row27686Orientation.signs 73 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a03150314031862176216021a9409840914084a743a742a7617597a387a375a392a390a380a3a273827380739143a072a13287a182a1a471a3715371437170317621a940) = box27686_3_gram696_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a03150314031862176216021a9409840914084a743a742a7617597a387a375a392a390a380a3a273827380739143a072a13287a182a1a471a3715371437170317621a940 box27686_3_gram696_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a0315031 box27686_3_gram696_run32_eq (box27686_3_gram696_run64_eq))

def box27686_3_gram696 : Tree 12 := .close 73 0x6431649063b996b8b39898b661a5609490a3a693649360528621a9409840964086b984a798b6637561756394609487a375a390a380a350a3827352736492a132967164718261a6519741a3414231a03150314031862176216021a9409840914084a743a742a7617597a387a375a392a390a380a3a273827380739143a072a13287a182a1a471a3715371437170317621a940
private theorem box27686_3_gram696_checked : box27686_3_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram696_run (by decide +kernel)

private def box27686_3_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram695_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940))).map Grid.toRows)
private def box27686_3_gram697_run0 : Option (Grid 12) := box27686_3_gram697_run0Rows.map Grid.ofRows
private theorem box27686_3_gram697_run0_eq : (box27686_3_gram695_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940)) = box27686_3_gram697_run0 := by decide +kernel

private theorem box27686_3_gram697_run : box27686_3_gram695_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940) = box27686_3_gram697_run0 :=
  box27686_3_gram697_run0_eq

def box27686_3_gram697 : Tree 12 := .close 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940
private theorem box27686_3_gram697_checked : box27686_3_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram697_run (by decide +kernel)

def box27686_3_gram695 : Tree 12 := .split 67 0x6475617554a1a471a03140317621213032102173a13221303210a273217321303210213032102173a07264512130321043a7617575a321735471a3715371703176212130321061a5a67587a375a371a32173a6537653635254a1a471a37121303210a17575a371a352732173a371537121306320321075a371a321736072a371537121303210 1 7 (-45060990980884) box27686_3_gram696 box27686_3_gram697
private theorem box27686_3_gram695_checked : box27686_3_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram694_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram695_run box27686_3_gram695_left_eq box27686_3_gram695_right_eq box27686_3_gram696_checked box27686_3_gram697_checked

private def box27686_3_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram694_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a775a3a27363722130321021a7a27376a2a37153712130321021a771a575a3a2732130321021a7a2732130321021a7a273213032102173a37121303210))).map Grid.toRows)
private def box27686_3_gram698_run0 : Option (Grid 12) := box27686_3_gram698_run0Rows.map Grid.ofRows
private theorem box27686_3_gram698_run0_eq : (box27686_3_gram694_right.bind (run row27686Orientation.signs 32 0x21a7a27352732130321021a775a3a27363722130321021a7a27376a2a37153712130321021a771a575a3a2732130321021a7a2732130321021a7a273213032102173a37121303210)) = box27686_3_gram698_run0 := by decide +kernel

private def box27686_3_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram698_run0.bind (run row27686Orientation.signs 4 0x21a7a27352732130))).map Grid.toRows)
private def box27686_3_gram698_run32 : Option (Grid 12) := box27686_3_gram698_run32Rows.map Grid.ofRows
private theorem box27686_3_gram698_run32_eq : (box27686_3_gram698_run0.bind (run row27686Orientation.signs 4 0x21a7a27352732130)) = box27686_3_gram698_run32 := by decide +kernel

private theorem box27686_3_gram698_run : box27686_3_gram694_right.bind (run row27686Orientation.signs 36 0x21a7a27352732130321021a775a3a27363722130321021a7a27376a2a37153712130321021a771a575a3a2732130321021a7a2732130321021a7a273213032102173a37121303210) = box27686_3_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21a7a27352732130321021a775a3a27363722130321021a7a27376a2a37153712130321021a771a575a3a2732130321021a7a2732130321021a7a273213032102173a37121303210 box27686_3_gram698_run0_eq (box27686_3_gram698_run32_eq)

private def box27686_3_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram698_run32 0 0 1 7 (-41933098575145) false).map Grid.toRows)
private def box27686_3_gram698_left : Option (Grid 12) := box27686_3_gram698_leftRows.map Grid.ofRows
private theorem box27686_3_gram698_left_eq : splitChild? row27686Orientation.signs box27686_3_gram698_run32 0 0 1 7 (-41933098575145) false = box27686_3_gram698_left := by decide +kernel

private def box27686_3_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram698_run32 0 0 1 7 (-41933098575145) true).map Grid.toRows)
private def box27686_3_gram698_right : Option (Grid 12) := box27686_3_gram698_rightRows.map Grid.ofRows
private theorem box27686_3_gram698_right_eq : splitChild? row27686Orientation.signs box27686_3_gram698_run32 0 0 1 7 (-41933098575145) true = box27686_3_gram698_right := by decide +kernel

private def box27686_3_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram698_left.bind (run row27686Orientation.signs 17 0x2130321021a761a5a2732130321021a7a653635252a3a2735273a371537121303210))).map Grid.toRows)
private def box27686_3_gram699_run0 : Option (Grid 12) := box27686_3_gram699_run0Rows.map Grid.ofRows
private theorem box27686_3_gram699_run0_eq : (box27686_3_gram698_left.bind (run row27686Orientation.signs 17 0x2130321021a761a5a2732130321021a7a653635252a3a2735273a371537121303210)) = box27686_3_gram699_run0 := by decide +kernel

private theorem box27686_3_gram699_run : box27686_3_gram698_left.bind (run row27686Orientation.signs 17 0x2130321021a761a5a2732130321021a7a653635252a3a2735273a371537121303210) = box27686_3_gram699_run0 :=
  box27686_3_gram699_run0_eq

private def box27686_3_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram699_run0 0 0 1 10 (171228670859736) false).map Grid.toRows)
private def box27686_3_gram699_left : Option (Grid 12) := box27686_3_gram699_leftRows.map Grid.ofRows
private theorem box27686_3_gram699_left_eq : splitChild? row27686Orientation.signs box27686_3_gram699_run0 0 0 1 10 (171228670859736) false = box27686_3_gram699_left := by decide +kernel

private def box27686_3_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram699_run0 0 0 1 10 (171228670859736) true).map Grid.toRows)
private def box27686_3_gram699_right : Option (Grid 12) := box27686_3_gram699_rightRows.map Grid.ofRows
private theorem box27686_3_gram699_right_eq : splitChild? row27686Orientation.signs box27686_3_gram699_run0 0 0 1 10 (171228670859736) true = box27686_3_gram699_right := by decide +kernel

private def box27686_3_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram699_left.bind (run row27686Orientation.signs 22 0xa9402130321021a7a27340312130321043a721a761a5a675a27376a287a175a154a1a471a031a62121303210))).map Grid.toRows)
private def box27686_3_gram700_run0 : Option (Grid 12) := box27686_3_gram700_run0Rows.map Grid.ofRows
private theorem box27686_3_gram700_run0_eq : (box27686_3_gram699_left.bind (run row27686Orientation.signs 22 0xa9402130321021a7a27340312130321043a721a761a5a675a27376a287a175a154a1a471a031a62121303210)) = box27686_3_gram700_run0 := by decide +kernel

private theorem box27686_3_gram700_run : box27686_3_gram699_left.bind (run row27686Orientation.signs 22 0xa9402130321021a7a27340312130321043a721a761a5a675a27376a287a175a154a1a471a031a62121303210) = box27686_3_gram700_run0 :=
  box27686_3_gram700_run0_eq

private def box27686_3_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram700_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram700_left : Option (Grid 12) := box27686_3_gram700_leftRows.map Grid.ofRows
private theorem box27686_3_gram700_left_eq : splitChild? row27686Orientation.signs box27686_3_gram700_run0 0 0 3 7 (47006963527554) false = box27686_3_gram700_left := by decide +kernel

private def box27686_3_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram700_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram700_right : Option (Grid 12) := box27686_3_gram700_rightRows.map Grid.ofRows
private theorem box27686_3_gram700_right_eq : splitChild? row27686Orientation.signs box27686_3_gram700_run0 0 0 3 7 (47006963527554) true = box27686_3_gram700_right := by decide +kernel

private def box27686_3_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram700_left.bind (run row27686Orientation.signs 32 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140213042a721a7617575a390a380a3a2738273914382a15371a0314031762132a0a9402130321084a743a721a787a375a390a3a2738073a072a371537143717031))).map Grid.toRows)
private def box27686_3_gram701_run0 : Option (Grid 12) := box27686_3_gram701_run0Rows.map Grid.ofRows
private theorem box27686_3_gram701_run0_eq : (box27686_3_gram700_left.bind (run row27686Orientation.signs 32 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140213042a721a7617575a390a380a3a2738273914382a15371a0314031762132a0a9402130321084a743a721a787a375a390a3a2738073a072a371537143717031)) = box27686_3_gram701_run0 := by decide +kernel

private def box27686_3_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram701_run0.bind (run row27686Orientation.signs 32 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140))).map Grid.toRows)
private def box27686_3_gram701_run32 : Option (Grid 12) := box27686_3_gram701_run32Rows.map Grid.ofRows
private theorem box27686_3_gram701_run32_eq : (box27686_3_gram701_run0.bind (run row27686Orientation.signs 32 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140)) = box27686_3_gram701_run32 := by decide +kernel

private def box27686_3_gram701_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram701_run32.bind (run row27686Orientation.signs 19 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261))).map Grid.toRows)
private def box27686_3_gram701_run64 : Option (Grid 12) := box27686_3_gram701_run64Rows.map Grid.ofRows
private theorem box27686_3_gram701_run64_eq : (box27686_3_gram701_run32.bind (run row27686Orientation.signs 19 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261)) = box27686_3_gram701_run64 := by decide +kernel

private theorem box27686_3_gram701_run : box27686_3_gram700_left.bind (run row27686Orientation.signs 83 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140213042a721a7617575a390a380a3a2738273914382a15371a0314031762132a0a9402130321084a743a721a787a375a390a3a2738073a072a371537143717031) = box27686_3_gram701_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140213042a721a7617575a390a380a3a2738273914382a15371a0314031762132a0a9402130321084a743a721a787a375a390a3a2738073a072a371537143717031 box27686_3_gram701_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140 box27686_3_gram701_run32_eq (box27686_3_gram701_run64_eq))

def box27686_3_gram701 : Tree 12 := .close 83 0x61b8b1a8b19898b681b6ba86917661a597a396a3b193a963a653a382b162a632763281328261862132a0a94098409140213086b963b996b8b39821a798b661a56375b29492a390a3a273827382a19671a651974197314231a6218621762132a0a94098409140213042a721a7617575a390a380a3a2738273914382a15371a0314031762132a0a9402130321084a743a721a787a375a390a3a2738073a072a371537143717031
private theorem box27686_3_gram701_checked : box27686_3_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram701_run (by decide +kernel)

private def box27686_3_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram700_right.bind (run row27686Orientation.signs 32 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a2738273217380739143a37282a15471a65164514231a0314031a621762132a0a94043a721a7617587a3a2732173a372a0514031762132a021a7a2735073a072a371537143717031))).map Grid.toRows)
private def box27686_3_gram702_run0 : Option (Grid 12) := box27686_3_gram702_run0Rows.map Grid.ofRows
private theorem box27686_3_gram702_run0_eq : (box27686_3_gram700_right.bind (run row27686Orientation.signs 32 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a2738273217380739143a37282a15471a65164514231a0314031a621762132a0a94043a721a7617587a3a2732173a372a0514031762132a021a7a2735073a072a371537143717031)) = box27686_3_gram702_run0 := by decide +kernel

private def box27686_3_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram702_run0.bind (run row27686Orientation.signs 31 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a273827321738073))).map Grid.toRows)
private def box27686_3_gram702_run32 : Option (Grid 12) := box27686_3_gram702_run32Rows.map Grid.ofRows
private theorem box27686_3_gram702_run32_eq : (box27686_3_gram702_run0.bind (run row27686Orientation.signs 31 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a273827321738073)) = box27686_3_gram702_run32 := by decide +kernel

private theorem box27686_3_gram702_run : box27686_3_gram700_right.bind (run row27686Orientation.signs 63 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a2738273217380739143a37282a15471a65164514231a0314031a621762132a0a94043a721a7617587a3a2732173a372a0514031762132a021a7a2735073a072a371537143717031) = box27686_3_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a2738273217380739143a37282a15471a65164514231a0314031a621762132a0a94043a721a7617587a3a2732173a372a0514031762132a021a7a2735073a072a371537143717031 box27686_3_gram702_run0_eq (box27686_3_gram702_run32_eq)

def box27686_3_gram702 : Tree 12 := .close 63 0x649060a996b898b690a3649296716471a6519741973186217621602192a0a9409840914084a742a721a761a5647587a392a390a380a3a2738273217380739143a37282a15471a65164514231a0314031a621762132a0a94043a721a7617587a3a2732173a372a0514031762132a021a7a2735073a072a371537143717031
private theorem box27686_3_gram702_checked : box27686_3_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram700_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram702_run (by decide +kernel)

def box27686_3_gram700 : Tree 12 := .split 22 0xa9402130321021a7a27340312130321043a721a761a5a675a27376a287a175a154a1a471a031a62121303210 3 7 (47006963527554) box27686_3_gram701 box27686_3_gram702
private theorem box27686_3_gram700_checked : box27686_3_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram700_run box27686_3_gram700_left_eq box27686_3_gram700_right_eq box27686_3_gram701_checked box27686_3_gram702_checked

private def box27686_3_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram699_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a321321021a721a3a273a3713210))).map Grid.toRows)
private def box27686_3_gram703_run0 : Option (Grid 12) := box27686_3_gram703_run0Rows.map Grid.ofRows
private theorem box27686_3_gram703_run0_eq : (box27686_3_gram699_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a321321021a721a3a273a3713210)) = box27686_3_gram703_run0 := by decide +kernel

private theorem box27686_3_gram703_run : box27686_3_gram699_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a321321021a721a3a273a3713210) = box27686_3_gram703_run0 :=
  box27686_3_gram703_run0_eq

def box27686_3_gram703 : Tree 12 := .close 11 0x312032a721a7a273a321321021a721a3a273a3713210
private theorem box27686_3_gram703_checked : box27686_3_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram703_run (by decide +kernel)

def box27686_3_gram699 : Tree 12 := .split 17 0x2130321021a761a5a2732130321021a7a653635252a3a2735273a371537121303210 1 10 (171228670859736) box27686_3_gram700 box27686_3_gram703
private theorem box27686_3_gram699_checked : box27686_3_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram699_run box27686_3_gram699_left_eq box27686_3_gram699_right_eq box27686_3_gram700_checked box27686_3_gram703_checked

private def box27686_3_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram698_right.bind (run row27686Orientation.signs 32 0xa69396a2a3729632a621a321632192a0a9402130321021a7a175617575a390a3a273a372a03140317621a321a9402130321043a721a771a561a5a67575a3a273a653a0726352a471a371537170313210))).map Grid.toRows)
private def box27686_3_gram704_run0 : Option (Grid 12) := box27686_3_gram704_run0Rows.map Grid.ofRows
private theorem box27686_3_gram704_run0_eq : (box27686_3_gram698_right.bind (run row27686Orientation.signs 32 0xa69396a2a3729632a621a321632192a0a9402130321021a7a175617575a390a3a273a372a03140317621a321a9402130321043a721a771a561a5a67575a3a273a653a0726352a471a371537170313210)) = box27686_3_gram704_run0 := by decide +kernel

private def box27686_3_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram704_run0.bind (run row27686Orientation.signs 8 0xa69396a2a3729632a621a321632192a0))).map Grid.toRows)
private def box27686_3_gram704_run32 : Option (Grid 12) := box27686_3_gram704_run32Rows.map Grid.ofRows
private theorem box27686_3_gram704_run32_eq : (box27686_3_gram704_run0.bind (run row27686Orientation.signs 8 0xa69396a2a3729632a621a321632192a0)) = box27686_3_gram704_run32 := by decide +kernel

private theorem box27686_3_gram704_run : box27686_3_gram698_right.bind (run row27686Orientation.signs 40 0xa69396a2a3729632a621a321632192a0a9402130321021a7a175617575a390a3a273a372a03140317621a321a9402130321043a721a771a561a5a67575a3a273a653a0726352a471a371537170313210) = box27686_3_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa69396a2a3729632a621a321632192a0a9402130321021a7a175617575a390a3a273a372a03140317621a321a9402130321043a721a771a561a5a67575a3a273a653a0726352a471a371537170313210 box27686_3_gram704_run0_eq (box27686_3_gram704_run32_eq)

def box27686_3_gram704 : Tree 12 := .close 40 0xa69396a2a3729632a621a321632192a0a9402130321021a7a175617575a390a3a273a372a03140317621a321a9402130321043a721a771a561a5a67575a3a273a653a0726352a471a371537170313210
private theorem box27686_3_gram704_checked : box27686_3_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram704_run (by decide +kernel)

def box27686_3_gram698 : Tree 12 := .split 36 0x21a7a27352732130321021a775a3a27363722130321021a7a27376a2a37153712130321021a771a575a3a2732130321021a7a2732130321021a7a273213032102173a37121303210 1 7 (-41933098575145) box27686_3_gram699 box27686_3_gram704
private theorem box27686_3_gram698_checked : box27686_3_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram698_run box27686_3_gram698_left_eq box27686_3_gram698_right_eq box27686_3_gram699_checked box27686_3_gram704_checked

def box27686_3_gram694 : Tree 12 := .split 30 0x21732130321021732130321021732130321021733210217332a09230213075a3a273327070a2a072a3715371a931a031703171a5a17575a3a273a371 3 7 (34890056494875) box27686_3_gram695 box27686_3_gram698
theorem box27686_3_gram694_checked : box27686_3_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram654_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram694_run box27686_3_gram694_left_eq box27686_3_gram694_right_eq box27686_3_gram695_checked box27686_3_gram698_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
