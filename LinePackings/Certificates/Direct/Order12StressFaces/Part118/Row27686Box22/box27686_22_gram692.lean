module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram691_left.bind (run row27686Orientation.signs 7 0x63526320527360525371527375a1))).map Grid.toRows)
private def box27686_22_gram692_run0 : Option (Grid 12) := box27686_22_gram692_run0Rows.map Grid.ofRows
private theorem box27686_22_gram692_run0_eq : (box27686_22_gram691_left.bind (run row27686Orientation.signs 7 0x63526320527360525371527375a1)) = box27686_22_gram692_run0 := by decide +kernel

private theorem box27686_22_gram692_run : box27686_22_gram691_left.bind (run row27686Orientation.signs 7 0x63526320527360525371527375a1) = box27686_22_gram692_run0 :=
  box27686_22_gram692_run0_eq

private def box27686_22_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram692_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram692_left : Option (Grid 12) := box27686_22_gram692_leftRows.map Grid.ofRows
private theorem box27686_22_gram692_left_eq : splitChild? row27686Orientation.signs box27686_22_gram692_run0 0 0 3 7 (6571999275863) false = box27686_22_gram692_left := by decide +kernel

private def box27686_22_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram692_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram692_right : Option (Grid 12) := box27686_22_gram692_rightRows.map Grid.ofRows
private theorem box27686_22_gram692_right_eq : splitChild? row27686Orientation.signs box27686_22_gram692_run0 0 0 3 7 (6571999275863) true = box27686_22_gram692_right := by decide +kernel

private def box27686_22_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram692_left.bind (run row27686Orientation.signs 25 0x2130321061a52173a6212130321061a52173a6212130321061a5a2732173765363522130321075a352732173a653a3715371))).map Grid.toRows)
private def box27686_22_gram693_run0 : Option (Grid 12) := box27686_22_gram693_run0Rows.map Grid.ofRows
private theorem box27686_22_gram693_run0_eq : (box27686_22_gram692_left.bind (run row27686Orientation.signs 25 0x2130321061a52173a6212130321061a52173a6212130321061a5a2732173765363522130321075a352732173a653a3715371)) = box27686_22_gram693_run0 := by decide +kernel

private theorem box27686_22_gram693_run : box27686_22_gram692_left.bind (run row27686Orientation.signs 25 0x2130321061a52173a6212130321061a52173a6212130321061a5a2732173765363522130321075a352732173a653a3715371) = box27686_22_gram693_run0 :=
  box27686_22_gram693_run0_eq

private def box27686_22_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram693_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram693_left : Option (Grid 12) := box27686_22_gram693_leftRows.map Grid.ofRows
private theorem box27686_22_gram693_left_eq : splitChild? row27686Orientation.signs box27686_22_gram693_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram693_left := by decide +kernel

private def box27686_22_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram693_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram693_right : Option (Grid 12) := box27686_22_gram693_rightRows.map Grid.ofRows
private theorem box27686_22_gram693_right_eq : splitChild? row27686Orientation.signs box27686_22_gram693_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram693_right := by decide +kernel

private def box27686_22_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram693_left.bind (run row27686Orientation.signs 26 0x63717632857363524031a94061a5957487a3a2735273a0739143607275a1a4715471a3715371437197317031a621762121303210))).map Grid.toRows)
private def box27686_22_gram694_run0 : Option (Grid 12) := box27686_22_gram694_run0Rows.map Grid.ofRows
private theorem box27686_22_gram694_run0_eq : (box27686_22_gram693_left.bind (run row27686Orientation.signs 26 0x63717632857363524031a94061a5957487a3a2735273a0739143607275a1a4715471a3715371437197317031a621762121303210)) = box27686_22_gram694_run0 := by decide +kernel

private theorem box27686_22_gram694_run : box27686_22_gram693_left.bind (run row27686Orientation.signs 26 0x63717632857363524031a94061a5957487a3a2735273a0739143607275a1a4715471a3715371437197317031a621762121303210) = box27686_22_gram694_run0 :=
  box27686_22_gram694_run0_eq

private def box27686_22_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram694_run0 0 0 1 10 (124235271623635) false).map Grid.toRows)
private def box27686_22_gram694_left : Option (Grid 12) := box27686_22_gram694_leftRows.map Grid.ofRows
private theorem box27686_22_gram694_left_eq : splitChild? row27686Orientation.signs box27686_22_gram694_run0 0 0 1 10 (124235271623635) false = box27686_22_gram694_left := by decide +kernel

private def box27686_22_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram694_run0 0 0 1 10 (124235271623635) true).map Grid.toRows)
private def box27686_22_gram694_right : Option (Grid 12) := box27686_22_gram694_rightRows.map Grid.ofRows
private theorem box27686_22_gram694_right_eq : splitChild? row27686Orientation.signs box27686_22_gram694_run0 0 0 1 10 (124235271623635) true = box27686_22_gram694_right := by decide +kernel

private def box27686_22_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram694_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6968363528621984086b998b686a582a390a38493a983857382735273817380739671847153719731a9409840914084a761a587a390a380a38493a98380739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_22_gram695_run0 : Option (Grid 12) := box27686_22_gram695_run0Rows.map Grid.ofRows
private theorem box27686_22_gram695_run0_eq : (box27686_22_gram694_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6968363528621984086b998b686a582a390a38493a983857382735273817380739671847153719731a9409840914084a761a587a390a380a38493a98380739853954387a175a154a1a471a371a621)) = box27686_22_gram695_run0 := by decide +kernel

private def box27686_22_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram695_run0.bind (run row27686Orientation.signs 10 0x63b8b39898b6968363528621984086b998b686a5))).map Grid.toRows)
private def box27686_22_gram695_run32 : Option (Grid 12) := box27686_22_gram695_run32Rows.map Grid.ofRows
private theorem box27686_22_gram695_run32_eq : (box27686_22_gram695_run0.bind (run row27686Orientation.signs 10 0x63b8b39898b6968363528621984086b998b686a5)) = box27686_22_gram695_run32 := by decide +kernel

private theorem box27686_22_gram695_run : box27686_22_gram694_left.bind (run row27686Orientation.signs 42 0x63b8b39898b6968363528621984086b998b686a582a390a38493a983857382735273817380739671847153719731a9409840914084a761a587a390a380a38493a98380739853954387a175a154a1a471a371a621) = box27686_22_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b8b39898b6968363528621984086b998b686a582a390a38493a983857382735273817380739671847153719731a9409840914084a761a587a390a380a38493a98380739853954387a175a154a1a471a371a621 box27686_22_gram695_run0_eq (box27686_22_gram695_run32_eq)

def box27686_22_gram695 : Tree 12 := .close 42 0x63b8b39898b6968363528621984086b998b686a582a390a38493a983857382735273817380739671847153719731a9409840914084a761a587a390a380a38493a98380739853954387a175a154a1a471a371a621
private theorem box27686_22_gram695_checked : box27686_22_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram695_run (by decide +kernel)

private def box27686_22_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram694_right.bind (run row27686Orientation.signs 32 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a9836352605264a1647154715371a0515031a621a940984061a575a390a38493a9835273807350739853954384715371a031a62184a787a375a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram696_run0 : Option (Grid 12) := box27686_22_gram696_run0Rows.map Grid.ofRows
private theorem box27686_22_gram696_run0_eq : (box27686_22_gram694_right.bind (run row27686Orientation.signs 32 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a9836352605264a1647154715371a0515031a621a940984061a575a390a38493a9835273807350739853954384715371a031a62184a787a375a3a27387a175a154a1a471a371)) = box27686_22_gram696_run0 := by decide +kernel

private def box27686_22_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram696_run0.bind (run row27686Orientation.signs 17 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a98363526052))).map Grid.toRows)
private def box27686_22_gram696_run32 : Option (Grid 12) := box27686_22_gram696_run32Rows.map Grid.ofRows
private theorem box27686_22_gram696_run32_eq : (box27686_22_gram696_run0.bind (run row27686Orientation.signs 17 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a98363526052)) = box27686_22_gram696_run32 := by decide +kernel

private theorem box27686_22_gram696_run : box27686_22_gram694_right.bind (run row27686Orientation.signs 49 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a9836352605264a1647154715371a0515031a621a940984061a575a390a38493a9835273807350739853954384715371a031a62184a787a375a3a27387a175a154a1a471a371) = box27686_22_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a9836352605264a1647154715371a0515031a621a940984061a575a390a38493a9835273807350739853954384715371a031a62184a787a375a3a27387a175a154a1a471a371 box27686_22_gram696_run0_eq (box27686_22_gram696_run32_eq)

private def box27686_22_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram696_run32 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram696_left : Option (Grid 12) := box27686_22_gram696_leftRows.map Grid.ofRows
private theorem box27686_22_gram696_left_eq : splitChild? row27686Orientation.signs box27686_22_gram696_run32 0 0 3 7 (646575840793) false = box27686_22_gram696_left := by decide +kernel

private def box27686_22_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram696_run32 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram696_right : Option (Grid 12) := box27686_22_gram696_rightRows.map Grid.ofRows
private theorem box27686_22_gram696_right_eq : splitChild? row27686Orientation.signs box27686_22_gram696_run32 0 0 3 7 (646575840793) true = box27686_22_gram696_right := by decide +kernel

private def box27686_22_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram696_left.bind (run row27686Orientation.signs 32 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471537150314031a6217621a940984095402130321084a7957487a375a392a390a380a38493a983a27352732173a0738073507376327032a3715371437197317031))).map Grid.toRows)
private def box27686_22_gram697_run0 : Option (Grid 12) := box27686_22_gram697_run0Rows.map Grid.ofRows
private theorem box27686_22_gram697_run0_eq : (box27686_22_gram696_left.bind (run row27686Orientation.signs 32 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471537150314031a6217621a940984095402130321084a7957487a375a392a390a380a38493a983a27352732173a0738073507376327032a3715371437197317031)) = box27686_22_gram697_run0 := by decide +kernel

private def box27686_22_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram697_run0.bind (run row27686Orientation.signs 15 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471))).map Grid.toRows)
private def box27686_22_gram697_run32 : Option (Grid 12) := box27686_22_gram697_run32Rows.map Grid.ofRows
private theorem box27686_22_gram697_run32_eq : (box27686_22_gram697_run0.bind (run row27686Orientation.signs 15 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471)) = box27686_22_gram697_run32 := by decide +kernel

private theorem box27686_22_gram697_run : box27686_22_gram696_left.bind (run row27686Orientation.signs 47 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471537150314031a6217621a940984095402130321084a7957487a375a392a390a380a38493a983a27352732173a0738073507376327032a3715371437197317031) = box27686_22_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471537150314031a6217621a940984095402130321084a7957487a375a392a390a380a38493a983a27352732173a0738073507376327032a3715371437197317031 box27686_22_gram697_run0_eq (box27686_22_gram697_run32_eq)

def box27686_22_gram697 : Tree 12 := .close 47 0x649060a996b898b686a590a3a693a9838573a07396526352605270326471537150314031a6217621a940984095402130321084a7957487a375a392a390a380a38493a983a27352732173a0738073507376327032a3715371437197317031
private theorem box27686_22_gram697_checked : box27686_22_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram697_run (by decide +kernel)

private def box27686_22_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram696_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a98398738573975395629652635287a153719731a6219840954084a7957497a387a375a392a390a380a38493a983a2735273817350739143a37143719731))).map Grid.toRows)
private def box27686_22_gram698_run0 : Option (Grid 12) := box27686_22_gram698_run0Rows.map Grid.ofRows
private theorem box27686_22_gram698_run0_eq : (box27686_22_gram696_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a98398738573975395629652635287a153719731a6219840954084a7957497a387a375a392a390a380a38493a983a2735273817350739143a37143719731)) = box27686_22_gram698_run0 := by decide +kernel

private def box27686_22_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram698_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6))).map Grid.toRows)
private def box27686_22_gram698_run32 : Option (Grid 12) := box27686_22_gram698_run32Rows.map Grid.ofRows
private theorem box27686_22_gram698_run32_eq : (box27686_22_gram698_run0.bind (run row27686Orientation.signs 3 0x63a996b898b6)) = box27686_22_gram698_run32 := by decide +kernel

private theorem box27686_22_gram698_run : box27686_22_gram696_right.bind (run row27686Orientation.signs 35 0x63a996b898b686a5a98398738573975395629652635287a153719731a6219840954084a7957497a387a375a392a390a380a38493a983a2735273817350739143a37143719731) = box27686_22_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63a996b898b686a5a98398738573975395629652635287a153719731a6219840954084a7957497a387a375a392a390a380a38493a983a2735273817350739143a37143719731 box27686_22_gram698_run0_eq (box27686_22_gram698_run32_eq)

def box27686_22_gram698 : Tree 12 := .close 35 0x63a996b898b686a5a98398738573975395629652635287a153719731a6219840954084a7957497a387a375a392a390a380a38493a983a2735273817350739143a37143719731
private theorem box27686_22_gram698_checked : box27686_22_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram698_run (by decide +kernel)

def box27686_22_gram696 : Tree 12 := .split 49 0x86b9984090a38493a9839840961090a38493a983a940984090a38493a9836352605264a1647154715371a0515031a621a940984061a575a390a38493a9835273807350739853954384715371a031a62184a787a375a3a27387a175a154a1a471a371 3 7 (646575840793) box27686_22_gram697 box27686_22_gram698
private theorem box27686_22_gram696_checked : box27686_22_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram696_run box27686_22_gram696_left_eq box27686_22_gram696_right_eq box27686_22_gram697_checked box27686_22_gram698_checked

def box27686_22_gram694 : Tree 12 := .split 26 0x63717632857363524031a94061a5957487a3a2735273a0739143607275a1a4715471a3715371437197317031a621762121303210 1 10 (124235271623635) box27686_22_gram695 box27686_22_gram696
private theorem box27686_22_gram694_checked : box27686_22_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram694_run box27686_22_gram694_left_eq box27686_22_gram694_right_eq box27686_22_gram695_checked box27686_22_gram696_checked

private def box27686_22_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram693_right.bind (run row27686Orientation.signs 32 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a27382732173607270326471547153719731a621762160215021213032106175a27352732173403176212130321087a32173a073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram699_run0 : Option (Grid 12) := box27686_22_gram699_run0Rows.map Grid.ofRows
private theorem box27686_22_gram699_run0_eq : (box27686_22_gram693_right.bind (run row27686Orientation.signs 32 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a27382732173607270326471547153719731a621762160215021213032106175a27352732173403176212130321087a32173a073914387a175a1a471a37143717031)) = box27686_22_gram699_run0 := by decide +kernel

private def box27686_22_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram699_run0.bind (run row27686Orientation.signs 21 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a273))).map Grid.toRows)
private def box27686_22_gram699_run32 : Option (Grid 12) := box27686_22_gram699_run32Rows.map Grid.ofRows
private theorem box27686_22_gram699_run32_eq : (box27686_22_gram699_run0.bind (run row27686Orientation.signs 21 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a273)) = box27686_22_gram699_run32 := by decide +kernel

private theorem box27686_22_gram699_run : box27686_22_gram693_right.bind (run row27686Orientation.signs 53 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a27382732173607270326471547153719731a621762160215021213032106175a27352732173403176212130321087a32173a073914387a175a1a471a37143717031) = box27686_22_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a27382732173607270326471547153719731a621762160215021213032106175a27352732173403176212130321087a32173a073914387a175a1a471a37143717031 box27686_22_gram699_run0_eq (box27686_22_gram699_run32_eq)

private def box27686_22_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram699_run32 0 0 1 10 (124235271623635) false).map Grid.toRows)
private def box27686_22_gram699_left : Option (Grid 12) := box27686_22_gram699_leftRows.map Grid.ofRows
private theorem box27686_22_gram699_left_eq : splitChild? row27686Orientation.signs box27686_22_gram699_run32 0 0 1 10 (124235271623635) false = box27686_22_gram699_left := by decide +kernel

private def box27686_22_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram699_run32 0 0 1 10 (124235271623635) true).map Grid.toRows)
private def box27686_22_gram699_right : Option (Grid 12) := box27686_22_gram699_rightRows.map Grid.ofRows
private theorem box27686_22_gram699_right_eq : splitChild? row27686Orientation.signs box27686_22_gram699_run32 0 0 1 10 (124235271623635) true = box27686_22_gram699_right := by decide +kernel

private def box27686_22_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram699_left.bind (run row27686Orientation.signs 32 0x649096b898b690a3a983867164717621a0216021a9409840961084a798b661a587a390a380a38493a983a273807398539543763287a154a1a471a371a62186216321a0216021a9409610))).map Grid.toRows)
private def box27686_22_gram700_run0 : Option (Grid 12) := box27686_22_gram700_run0Rows.map Grid.ofRows
private theorem box27686_22_gram700_run0_eq : (box27686_22_gram699_left.bind (run row27686Orientation.signs 32 0x649096b898b690a3a983867164717621a0216021a9409840961084a798b661a587a390a380a38493a983a273807398539543763287a154a1a471a371a62186216321a0216021a9409610)) = box27686_22_gram700_run0 := by decide +kernel

private def box27686_22_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram700_run0.bind (run row27686Orientation.signs 5 0x649096b898b690a3a983))).map Grid.toRows)
private def box27686_22_gram700_run32 : Option (Grid 12) := box27686_22_gram700_run32Rows.map Grid.ofRows
private theorem box27686_22_gram700_run32_eq : (box27686_22_gram700_run0.bind (run row27686Orientation.signs 5 0x649096b898b690a3a983)) = box27686_22_gram700_run32 := by decide +kernel

private theorem box27686_22_gram700_run : box27686_22_gram699_left.bind (run row27686Orientation.signs 37 0x649096b898b690a3a983867164717621a0216021a9409840961084a798b661a587a390a380a38493a983a273807398539543763287a154a1a471a371a62186216321a0216021a9409610) = box27686_22_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x649096b898b690a3a983867164717621a0216021a9409840961084a798b661a587a390a380a38493a983a273807398539543763287a154a1a471a371a62186216321a0216021a9409610 box27686_22_gram700_run0_eq (box27686_22_gram700_run32_eq)

def box27686_22_gram700 : Tree 12 := .close 37 0x649096b898b690a3a983867164717621a0216021a9409840961084a798b661a587a390a380a38493a983a273807398539543763287a154a1a471a371a62186216321a0216021a9409610
private theorem box27686_22_gram700_checked : box27686_22_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram700_run (by decide +kernel)

private def box27686_22_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram699_right.bind (run row27686Orientation.signs 32 0x43b9b496b396b376b794639496749753956276326471762163216490964061a592a390a36493527363726072763264715371a62176216321a0216021a940961061a590a3b783a27375a1a471a371a021))).map Grid.toRows)
private def box27686_22_gram701_run0 : Option (Grid 12) := box27686_22_gram701_run0Rows.map Grid.ofRows
private theorem box27686_22_gram701_run0_eq : (box27686_22_gram699_right.bind (run row27686Orientation.signs 32 0x43b9b496b396b376b794639496749753956276326471762163216490964061a592a390a36493527363726072763264715371a62176216321a0216021a940961061a590a3b783a27375a1a471a371a021)) = box27686_22_gram701_run0 := by decide +kernel

private def box27686_22_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram701_run0.bind (run row27686Orientation.signs 8 0x43b9b496b396b376b794639496749753))).map Grid.toRows)
private def box27686_22_gram701_run32 : Option (Grid 12) := box27686_22_gram701_run32Rows.map Grid.ofRows
private theorem box27686_22_gram701_run32_eq : (box27686_22_gram701_run0.bind (run row27686Orientation.signs 8 0x43b9b496b396b376b794639496749753)) = box27686_22_gram701_run32 := by decide +kernel

private theorem box27686_22_gram701_run : box27686_22_gram699_right.bind (run row27686Orientation.signs 40 0x43b9b496b396b376b794639496749753956276326471762163216490964061a592a390a36493527363726072763264715371a62176216321a0216021a940961061a590a3b783a27375a1a471a371a021) = box27686_22_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x43b9b496b396b376b794639496749753956276326471762163216490964061a592a390a36493527363726072763264715371a62176216321a0216021a940961061a590a3b783a27375a1a471a371a021 box27686_22_gram701_run0_eq (box27686_22_gram701_run32_eq)

def box27686_22_gram701 : Tree 12 := .close 40 0x43b9b496b396b376b794639496749753956276326471762163216490964061a592a390a36493527363726072763264715371a62176216321a0216021a940961061a590a3b783a27375a1a471a371a021
private theorem box27686_22_gram701_checked : box27686_22_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram701_run (by decide +kernel)

def box27686_22_gram699 : Tree 12 := .split 53 0x90a3a9402130321098b661a595748573a27382732173a6218621a0216021645021309610321061a5a27382732173607270326471547153719731a621762160215021213032106175a27352732173403176212130321087a32173a073914387a175a1a471a37143717031 1 10 (124235271623635) box27686_22_gram700 box27686_22_gram701
private theorem box27686_22_gram699_checked : box27686_22_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram699_run box27686_22_gram699_left_eq box27686_22_gram699_right_eq box27686_22_gram700_checked box27686_22_gram701_checked

def box27686_22_gram693 : Tree 12 := .split 25 0x2130321061a52173a6212130321061a52173a6212130321061a5a2732173765363522130321075a352732173a653a3715371 1 7 (-59722300216938) box27686_22_gram694 box27686_22_gram699
private theorem box27686_22_gram693_checked : box27686_22_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram693_run box27686_22_gram693_left_eq box27686_22_gram693_right_eq box27686_22_gram694_checked box27686_22_gram699_checked

private def box27686_22_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram692_right.bind (run row27686Orientation.signs 29 0x61a521737653a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173213032102173213032102173a653a371))).map Grid.toRows)
private def box27686_22_gram702_run0 : Option (Grid 12) := box27686_22_gram702_run0Rows.map Grid.ofRows
private theorem box27686_22_gram702_run0_eq : (box27686_22_gram692_right.bind (run row27686Orientation.signs 29 0x61a521737653a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173213032102173213032102173a653a371)) = box27686_22_gram702_run0 := by decide +kernel

private theorem box27686_22_gram702_run : box27686_22_gram692_right.bind (run row27686Orientation.signs 29 0x61a521737653a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173213032102173213032102173a653a371) = box27686_22_gram702_run0 :=
  box27686_22_gram702_run0_eq

private def box27686_22_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram702_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram702_left : Option (Grid 12) := box27686_22_gram702_leftRows.map Grid.ofRows
private theorem box27686_22_gram702_left_eq : splitChild? row27686Orientation.signs box27686_22_gram702_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram702_left := by decide +kernel

private def box27686_22_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram702_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram702_right : Option (Grid 12) := box27686_22_gram702_rightRows.map Grid.ofRows
private theorem box27686_22_gram702_right_eq : splitChild? row27686Orientation.signs box27686_22_gram702_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram702_right := by decide +kernel

private def box27686_22_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram702_left.bind (run row27686Orientation.signs 32 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493a6217621a940984084a761a552738173807387a15371a62161a575a3765363524031a62161a587a3a2735273a073914375a1a471a371537143717031a6213210))).map Grid.toRows)
private def box27686_22_gram703_run0 : Option (Grid 12) := box27686_22_gram703_run0Rows.map Grid.ofRows
private theorem box27686_22_gram703_run0_eq : (box27686_22_gram702_left.bind (run row27686Orientation.signs 32 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493a6217621a940984084a761a552738173807387a15371a62161a575a3765363524031a62161a587a3a2735273a073914375a1a471a371537143717031a6213210)) = box27686_22_gram703_run0 := by decide +kernel

private def box27686_22_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram703_run0.bind (run row27686Orientation.signs 22 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493))).map Grid.toRows)
private def box27686_22_gram703_run32 : Option (Grid 12) := box27686_22_gram703_run32Rows.map Grid.ofRows
private theorem box27686_22_gram703_run32_eq : (box27686_22_gram703_run0.bind (run row27686Orientation.signs 22 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493)) = box27686_22_gram703_run32 := by decide +kernel

private theorem box27686_22_gram703_run : box27686_22_gram702_left.bind (run row27686Orientation.signs 54 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493a6217621a940984084a761a552738173807387a15371a62161a575a3765363524031a62161a587a3a2735273a073914375a1a471a371537143717031a6213210) = box27686_22_gram703_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493a6217621a940984084a761a552738173807387a15371a62161a575a3765363524031a62161a587a3a2735273a073914375a1a471a371537143717031a6213210 box27686_22_gram703_run0_eq (box27686_22_gram703_run32_eq)

private def box27686_22_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram703_run32 0 0 1 10 (124235271623635) false).map Grid.toRows)
private def box27686_22_gram703_left : Option (Grid 12) := box27686_22_gram703_leftRows.map Grid.ofRows
private theorem box27686_22_gram703_left_eq : splitChild? row27686Orientation.signs box27686_22_gram703_run32 0 0 1 10 (124235271623635) false = box27686_22_gram703_left := by decide +kernel

private def box27686_22_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram703_run32 0 0 1 10 (124235271623635) true).map Grid.toRows)
private def box27686_22_gram703_right : Option (Grid 12) := box27686_22_gram703_rightRows.map Grid.ofRows
private theorem box27686_22_gram703_right_eq : splitChild? row27686Orientation.signs box27686_22_gram703_run32 0 0 1 10 (124235271623635) true = box27686_22_gram703_right := by decide +kernel

private def box27686_22_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram703_left.bind (run row27686Orientation.signs 32 0x71838162873287a1826186b996b898b661a5817387a19671a62186219840914084a761a597a387a382a390a380a3a983a27382738173a073807387a1a471a371a621))).map Grid.toRows)
private def box27686_22_gram704_run0 : Option (Grid 12) := box27686_22_gram704_run0Rows.map Grid.ofRows
private theorem box27686_22_gram704_run0_eq : (box27686_22_gram703_left.bind (run row27686Orientation.signs 32 0x71838162873287a1826186b996b898b661a5817387a19671a62186219840914084a761a597a387a382a390a380a3a983a27382738173a073807387a1a471a371a621)) = box27686_22_gram704_run0 := by decide +kernel

private def box27686_22_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram704_run0.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_22_gram704_run32 : Option (Grid 12) := box27686_22_gram704_run32Rows.map Grid.ofRows
private theorem box27686_22_gram704_run32_eq : (box27686_22_gram704_run0.bind (run row27686Orientation.signs 1 0x7183)) = box27686_22_gram704_run32 := by decide +kernel

private theorem box27686_22_gram704_run : box27686_22_gram703_left.bind (run row27686Orientation.signs 33 0x71838162873287a1826186b996b898b661a5817387a19671a62186219840914084a761a597a387a382a390a380a3a983a27382738173a073807387a1a471a371a621) = box27686_22_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x71838162873287a1826186b996b898b661a5817387a19671a62186219840914084a761a597a387a382a390a380a3a983a27382738173a073807387a1a471a371a621 box27686_22_gram704_run0_eq (box27686_22_gram704_run32_eq)

def box27686_22_gram704 : Tree 12 := .close 33 0x71838162873287a1826186b996b898b661a5817387a19671a62186219840914084a761a597a387a382a390a380a3a983a27382738173a073807387a1a471a371a621
private theorem box27686_22_gram704_checked : box27686_22_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram704_run (by decide +kernel)

private def box27686_22_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram703_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671974186219840914086b961a582a390a38493a98382738173807387a19671847170519731a621a9409840914084a761a587a390a3a983a2738173a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram705_run0 : Option (Grid 12) := box27686_22_gram705_run0Rows.map Grid.ofRows
private theorem box27686_22_gram705_run0_eq : (box27686_22_gram703_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671974186219840914086b961a582a390a38493a98382738173807387a19671847170519731a621a9409840914084a761a587a390a3a983a2738173a0738073507387a175a1a471a371)) = box27686_22_gram705_run0 := by decide +kernel

private def box27686_22_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram705_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b696719741862198409140))).map Grid.toRows)
private def box27686_22_gram705_run32 : Option (Grid 12) := box27686_22_gram705_run32Rows.map Grid.ofRows
private theorem box27686_22_gram705_run32_eq : (box27686_22_gram705_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b696719741862198409140)) = box27686_22_gram705_run32 := by decide +kernel

private theorem box27686_22_gram705_run : box27686_22_gram703_right.bind (run row27686Orientation.signs 43 0x81628132826186b996b898b69671974186219840914086b961a582a390a38493a98382738173807387a19671847170519731a621a9409840914084a761a587a390a3a983a2738173a0738073507387a175a1a471a371) = box27686_22_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81628132826186b996b898b69671974186219840914086b961a582a390a38493a98382738173807387a19671847170519731a621a9409840914084a761a587a390a3a983a2738173a0738073507387a175a1a471a371 box27686_22_gram705_run0_eq (box27686_22_gram705_run32_eq)

def box27686_22_gram705 : Tree 12 := .close 43 0x81628132826186b996b898b69671974186219840914086b961a582a390a38493a98382738173807387a19671847170519731a621a9409840914084a761a587a390a3a983a2738173a0738073507387a175a1a471a371
private theorem box27686_22_gram705_checked : box27686_22_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram705_run (by decide +kernel)

def box27686_22_gram703 : Tree 12 := .split 54 0x84939731a940984084a790a3a9838073763287a1a940984084a790a38493a9838173635287a1984061a58493a6217621a940984084a761a552738173807387a15371a62161a575a3765363524031a62161a587a3a2735273a073914375a1a471a371537143717031a6213210 1 10 (124235271623635) box27686_22_gram704 box27686_22_gram705
private theorem box27686_22_gram703_checked : box27686_22_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram703_run box27686_22_gram703_left_eq box27686_22_gram703_right_eq box27686_22_gram704_checked box27686_22_gram705_checked

private def box27686_22_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram702_right.bind (run row27686Orientation.signs 24 0x703276212130321061a5a2732173a6212130321061a5a2732173213032104031a6212130321021739143a37143717031))).map Grid.toRows)
private def box27686_22_gram706_run0 : Option (Grid 12) := box27686_22_gram706_run0Rows.map Grid.ofRows
private theorem box27686_22_gram706_run0_eq : (box27686_22_gram702_right.bind (run row27686Orientation.signs 24 0x703276212130321061a5a2732173a6212130321061a5a2732173213032104031a6212130321021739143a37143717031)) = box27686_22_gram706_run0 := by decide +kernel

private theorem box27686_22_gram706_run : box27686_22_gram702_right.bind (run row27686Orientation.signs 24 0x703276212130321061a5a2732173a6212130321061a5a2732173213032104031a6212130321021739143a37143717031) = box27686_22_gram706_run0 :=
  box27686_22_gram706_run0_eq

private def box27686_22_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram706_run0 0 0 1 10 (124235271623635) false).map Grid.toRows)
private def box27686_22_gram706_left : Option (Grid 12) := box27686_22_gram706_leftRows.map Grid.ofRows
private theorem box27686_22_gram706_left_eq : splitChild? row27686Orientation.signs box27686_22_gram706_run0 0 0 1 10 (124235271623635) false = box27686_22_gram706_left := by decide +kernel

private def box27686_22_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram706_run0 0 0 1 10 (124235271623635) true).map Grid.toRows)
private def box27686_22_gram706_right : Option (Grid 12) := box27686_22_gram706_rightRows.map Grid.ofRows
private theorem box27686_22_gram706_right_eq : splitChild? row27686Orientation.signs box27686_22_gram706_run0 0 0 1 10 (124235271623635) true = box27686_22_gram706_right := by decide +kernel

private def box27686_22_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram706_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b686a561a590a38493a98385738173607264a19671847153719731a6216021a9409840914084a761a587a380a3a273a0738073763287a175a1a471a371a6216321))).map Grid.toRows)
private def box27686_22_gram707_run0 : Option (Grid 12) := box27686_22_gram707_run0Rows.map Grid.ofRows
private theorem box27686_22_gram707_run0_eq : (box27686_22_gram706_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b686a561a590a38493a98385738173607264a19671847153719731a6216021a9409840914084a761a587a380a3a273a0738073763287a175a1a471a371a6216321)) = box27686_22_gram707_run0 := by decide +kernel

private def box27686_22_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram707_run0.bind (run row27686Orientation.signs 5 0x8641649086b996b898b6))).map Grid.toRows)
private def box27686_22_gram707_run32 : Option (Grid 12) := box27686_22_gram707_run32Rows.map Grid.ofRows
private theorem box27686_22_gram707_run32_eq : (box27686_22_gram707_run0.bind (run row27686Orientation.signs 5 0x8641649086b996b898b6)) = box27686_22_gram707_run32 := by decide +kernel

private theorem box27686_22_gram707_run : box27686_22_gram706_left.bind (run row27686Orientation.signs 37 0x8641649086b996b898b686a561a590a38493a98385738173607264a19671847153719731a6216021a9409840914084a761a587a380a3a273a0738073763287a175a1a471a371a6216321) = box27686_22_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8641649086b996b898b686a561a590a38493a98385738173607264a19671847153719731a6216021a9409840914084a761a587a380a3a273a0738073763287a175a1a471a371a6216321 box27686_22_gram707_run0_eq (box27686_22_gram707_run32_eq)

def box27686_22_gram707 : Tree 12 := .close 37 0x8641649086b996b898b686a561a590a38493a98385738173607264a19671847153719731a6216021a9409840914084a761a587a380a3a273a0738073763287a175a1a471a371a6216321
private theorem box27686_22_gram707_checked : box27686_22_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram707_run (by decide +kernel)

private def box27686_22_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram706_right.bind (run row27686Orientation.signs 31 0x98b6957490a3857376329671a051973186216321a940914061a575a3827350739143547153714031a621a02143a787a3a27387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram708_run0 : Option (Grid 12) := box27686_22_gram708_run0Rows.map Grid.ofRows
private theorem box27686_22_gram708_run0_eq : (box27686_22_gram706_right.bind (run row27686Orientation.signs 31 0x98b6957490a3857376329671a051973186216321a940914061a575a3827350739143547153714031a621a02143a787a3a27387a175a182a1a471a371a051)) = box27686_22_gram708_run0 := by decide +kernel

private theorem box27686_22_gram708_run : box27686_22_gram706_right.bind (run row27686Orientation.signs 31 0x98b6957490a3857376329671a051973186216321a940914061a575a3827350739143547153714031a621a02143a787a3a27387a175a182a1a471a371a051) = box27686_22_gram708_run0 :=
  box27686_22_gram708_run0_eq

private def box27686_22_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram708_run0 0 0 3 7 (12497422710933) false).map Grid.toRows)
private def box27686_22_gram708_left : Option (Grid 12) := box27686_22_gram708_leftRows.map Grid.ofRows
private theorem box27686_22_gram708_left_eq : splitChild? row27686Orientation.signs box27686_22_gram708_run0 0 0 3 7 (12497422710933) false = box27686_22_gram708_left := by decide +kernel

private def box27686_22_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram708_run0 0 0 3 7 (12497422710933) true).map Grid.toRows)
private def box27686_22_gram708_right : Option (Grid 12) := box27686_22_gram708_rightRows.map Grid.ofRows
private theorem box27686_22_gram708_right_eq : splitChild? row27686Orientation.signs box27686_22_gram708_run0 0 0 3 7 (12497422710933) true = box27686_22_gram708_right := by decide +kernel

private def box27686_22_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram708_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a58573967153719731a62176216321984091402130321086b984a798b687a375a390a380a38493a983a2732173a0738073985395439143763270329671a37163715371437197317031a9409140))).map Grid.toRows)
private def box27686_22_gram709_run0 : Option (Grid 12) := box27686_22_gram709_run0Rows.map Grid.ofRows
private theorem box27686_22_gram709_run0_eq : (box27686_22_gram708_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a58573967153719731a62176216321984091402130321086b984a798b687a375a390a380a38493a983a2732173a0738073985395439143763270329671a37163715371437197317031a9409140)) = box27686_22_gram709_run0 := by decide +kernel

private def box27686_22_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram709_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b686a58573967153719731a6217621))).map Grid.toRows)
private def box27686_22_gram709_run32 : Option (Grid 12) := box27686_22_gram709_run32Rows.map Grid.ofRows
private theorem box27686_22_gram709_run32_eq : (box27686_22_gram709_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b686a58573967153719731a6217621)) = box27686_22_gram709_run32 := by decide +kernel

private theorem box27686_22_gram709_run : box27686_22_gram708_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b686a58573967153719731a62176216321984091402130321086b984a798b687a375a390a380a38493a983a2732173a0738073985395439143763270329671a37163715371437197317031a9409140) = box27686_22_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b686a58573967153719731a62176216321984091402130321086b984a798b687a375a390a380a38493a983a2732173a0738073985395439143763270329671a37163715371437197317031a9409140 box27686_22_gram709_run0_eq (box27686_22_gram709_run32_eq)

def box27686_22_gram709 : Tree 12 := .close 43 0x63b996b8b39898b686a58573967153719731a62176216321984091402130321086b984a798b687a375a390a380a38493a983a2732173a0738073985395439143763270329671a37163715371437197317031a9409140
private theorem box27686_22_gram709_checked : box27686_22_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram709_run (by decide +kernel)

private def box27686_22_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram708_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a983857387a1967153719731a62176216321a940984091402130321086b984a798b687a375a390a380a381732173a07380739853954391439671a371437197317031a940))).map Grid.toRows)
private def box27686_22_gram710_run0 : Option (Grid 12) := box27686_22_gram710_run0Rows.map Grid.ofRows
private theorem box27686_22_gram710_run0_eq : (box27686_22_gram708_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a983857387a1967153719731a62176216321a940984091402130321086b984a798b687a375a390a380a381732173a07380739853954391439671a371437197317031a940)) = box27686_22_gram710_run0 := by decide +kernel

private def box27686_22_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram710_run0.bind (run row27686Orientation.signs 6 0x63a996b898b686a5a9838573))).map Grid.toRows)
private def box27686_22_gram710_run32 : Option (Grid 12) := box27686_22_gram710_run32Rows.map Grid.ofRows
private theorem box27686_22_gram710_run32_eq : (box27686_22_gram710_run0.bind (run row27686Orientation.signs 6 0x63a996b898b686a5a9838573)) = box27686_22_gram710_run32 := by decide +kernel

private theorem box27686_22_gram710_run : box27686_22_gram708_right.bind (run row27686Orientation.signs 38 0x63a996b898b686a5a983857387a1967153719731a62176216321a940984091402130321086b984a798b687a375a390a380a381732173a07380739853954391439671a371437197317031a940) = box27686_22_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a996b898b686a5a983857387a1967153719731a62176216321a940984091402130321086b984a798b687a375a390a380a381732173a07380739853954391439671a371437197317031a940 box27686_22_gram710_run0_eq (box27686_22_gram710_run32_eq)

def box27686_22_gram710 : Tree 12 := .close 38 0x63a996b898b686a5a983857387a1967153719731a62176216321a940984091402130321086b984a798b687a375a390a380a381732173a07380739853954391439671a371437197317031a940
private theorem box27686_22_gram710_checked : box27686_22_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram710_run (by decide +kernel)

def box27686_22_gram708 : Tree 12 := .split 31 0x98b6957490a3857376329671a051973186216321a940914061a575a3827350739143547153714031a621a02143a787a3a27387a175a182a1a471a371a051 3 7 (12497422710933) box27686_22_gram709 box27686_22_gram710
private theorem box27686_22_gram708_checked : box27686_22_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram708_run box27686_22_gram708_left_eq box27686_22_gram708_right_eq box27686_22_gram709_checked box27686_22_gram710_checked

def box27686_22_gram706 : Tree 12 := .split 24 0x703276212130321061a5a2732173a6212130321061a5a2732173213032104031a6212130321021739143a37143717031 1 10 (124235271623635) box27686_22_gram707 box27686_22_gram708
private theorem box27686_22_gram706_checked : box27686_22_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram706_run box27686_22_gram706_left_eq box27686_22_gram706_right_eq box27686_22_gram707_checked box27686_22_gram708_checked

def box27686_22_gram702 : Tree 12 := .split 29 0x61a521737653a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173213032102173213032102173a653a371 1 7 (-59722300216938) box27686_22_gram703 box27686_22_gram706
private theorem box27686_22_gram702_checked : box27686_22_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram702_run box27686_22_gram702_left_eq box27686_22_gram702_right_eq box27686_22_gram703_checked box27686_22_gram706_checked

def box27686_22_gram692 : Tree 12 := .split 7 0x63526320527360525371527375a1 3 7 (6571999275863) box27686_22_gram693 box27686_22_gram702
theorem box27686_22_gram692_checked : box27686_22_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram692_run box27686_22_gram692_left_eq box27686_22_gram692_right_eq box27686_22_gram693_checked box27686_22_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
