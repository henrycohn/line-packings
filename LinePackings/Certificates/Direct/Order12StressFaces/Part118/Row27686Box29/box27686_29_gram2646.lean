module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2645_left.bind (run row27686Orientation.signs 16 0xa65376536352527332a075a3a27363725371321075a32173a072a37170312130))).map Grid.toRows)
private def box27686_29_gram2646_run0 : Option (Grid 12) := box27686_29_gram2646_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2646_run0_eq : (box27686_29_gram2645_left.bind (run row27686Orientation.signs 16 0xa65376536352527332a075a3a27363725371321075a32173a072a37170312130)) = box27686_29_gram2646_run0 := by decide +kernel

private theorem box27686_29_gram2646_run : box27686_29_gram2645_left.bind (run row27686Orientation.signs 16 0xa65376536352527332a075a3a27363725371321075a32173a072a37170312130) = box27686_29_gram2646_run0 :=
  box27686_29_gram2646_run0_eq

private def box27686_29_gram2646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2646_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2646_left : Option (Grid 12) := box27686_29_gram2646_leftRows.map Grid.ofRows
private theorem box27686_29_gram2646_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2646_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2646_left := by decide +kernel

private def box27686_29_gram2646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2646_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2646_right : Option (Grid 12) := box27686_29_gram2646_rightRows.map Grid.ofRows
private theorem box27686_29_gram2646_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2646_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2646_right := by decide +kernel

private def box27686_29_gram2647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2646_left.bind (run row27686Orientation.signs 4 0x61a543a754a1a471))).map Grid.toRows)
private def box27686_29_gram2647_run0 : Option (Grid 12) := box27686_29_gram2647_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2647_run0_eq : (box27686_29_gram2646_left.bind (run row27686Orientation.signs 4 0x61a543a754a1a471)) = box27686_29_gram2647_run0 := by decide +kernel

private theorem box27686_29_gram2647_run : box27686_29_gram2646_left.bind (run row27686Orientation.signs 4 0x61a543a754a1a471) = box27686_29_gram2647_run0 :=
  box27686_29_gram2647_run0_eq

private def box27686_29_gram2647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2647_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2647_left : Option (Grid 12) := box27686_29_gram2647_leftRows.map Grid.ofRows
private theorem box27686_29_gram2647_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2647_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2647_left := by decide +kernel

private def box27686_29_gram2647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2647_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2647_right : Option (Grid 12) := box27686_29_gram2647_rightRows.map Grid.ofRows
private theorem box27686_29_gram2647_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2647_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2647_right := by decide +kernel

private def box27686_29_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2647_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram2648_run0 : Option (Grid 12) := box27686_29_gram2648_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2648_run0_eq : (box27686_29_gram2647_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram2648_run0 := by decide +kernel

private theorem box27686_29_gram2648_run : box27686_29_gram2647_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram2648_run0 :=
  box27686_29_gram2648_run0_eq

private def box27686_29_gram2648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2648_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2648_left : Option (Grid 12) := box27686_29_gram2648_leftRows.map Grid.ofRows
private theorem box27686_29_gram2648_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2648_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2648_left := by decide +kernel

private def box27686_29_gram2648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2648_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2648_right : Option (Grid 12) := box27686_29_gram2648_rightRows.map Grid.ofRows
private theorem box27686_29_gram2648_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2648_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2648_right := by decide +kernel

private def box27686_29_gram2649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2648_left.bind (run row27686Orientation.signs 17 0x32a0a940b38484a7a27381732173a07387a1403132a043a787a3a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2649_run0 : Option (Grid 12) := box27686_29_gram2649_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2649_run0_eq : (box27686_29_gram2648_left.bind (run row27686Orientation.signs 17 0x32a0a940b38484a7a27381732173a07387a1403132a043a787a3a072a37143717031)) = box27686_29_gram2649_run0 := by decide +kernel

private theorem box27686_29_gram2649_run : box27686_29_gram2648_left.bind (run row27686Orientation.signs 17 0x32a0a940b38484a7a27381732173a07387a1403132a043a787a3a072a37143717031) = box27686_29_gram2649_run0 :=
  box27686_29_gram2649_run0_eq

private def box27686_29_gram2649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2649_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2649_left : Option (Grid 12) := box27686_29_gram2649_leftRows.map Grid.ofRows
private theorem box27686_29_gram2649_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2649_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2649_left := by decide +kernel

private def box27686_29_gram2649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2649_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2649_right : Option (Grid 12) := box27686_29_gram2649_rightRows.map Grid.ofRows
private theorem box27686_29_gram2649_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2649_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2649_right := by decide +kernel

private def box27686_29_gram2650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2649_left.bind (run row27686Orientation.signs 27 0x32a0a05186219540914061a5a273827381732173507370515031a6219143537132a061a595748573507387a175a154a182a1a031a621))).map Grid.toRows)
private def box27686_29_gram2650_run0 : Option (Grid 12) := box27686_29_gram2650_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2650_run0_eq : (box27686_29_gram2649_left.bind (run row27686Orientation.signs 27 0x32a0a05186219540914061a5a273827381732173507370515031a6219143537132a061a595748573507387a175a154a182a1a031a621)) = box27686_29_gram2650_run0 := by decide +kernel

private theorem box27686_29_gram2650_run : box27686_29_gram2649_left.bind (run row27686Orientation.signs 27 0x32a0a05186219540914061a5a273827381732173507370515031a6219143537132a061a595748573507387a175a154a182a1a031a621) = box27686_29_gram2650_run0 :=
  box27686_29_gram2650_run0_eq

private def box27686_29_gram2650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2650_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2650_left : Option (Grid 12) := box27686_29_gram2650_leftRows.map Grid.ofRows
private theorem box27686_29_gram2650_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2650_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2650_left := by decide +kernel

private def box27686_29_gram2650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2650_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2650_right : Option (Grid 12) := box27686_29_gram2650_rightRows.map Grid.ofRows
private theorem box27686_29_gram2650_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2650_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2650_right := by decide +kernel

private def box27686_29_gram2651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2650_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_29_gram2651_run0 : Option (Grid 12) := box27686_29_gram2651_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2651_run0_eq : (box27686_29_gram2650_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621)) = box27686_29_gram2651_run0 := by decide +kernel

private def box27686_29_gram2651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2651_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_29_gram2651_run32 : Option (Grid 12) := box27686_29_gram2651_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2651_run32_eq : (box27686_29_gram2651_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_29_gram2651_run32 := by decide +kernel

private theorem box27686_29_gram2651_run : box27686_29_gram2650_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621) = box27686_29_gram2651_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621 box27686_29_gram2651_run0_eq (box27686_29_gram2651_run32_eq)

def box27686_29_gram2651 : Tree 12 := .close 37 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621
private theorem box27686_29_gram2651_checked : box27686_29_gram2651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2650_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2651_run (by decide +kernel)

private def box27686_29_gram2652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2650_right.bind (run row27686Orientation.signs 32 0xb781b761762161b881b6b17661a56175b794b1932173b162b7819731a6218621762132a0b29696756175b384957487a384a392a32173975395439143a07287a175a19671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2652_run0 : Option (Grid 12) := box27686_29_gram2652_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2652_run0_eq : (box27686_29_gram2650_right.bind (run row27686Orientation.signs 32 0xb781b761762161b881b6b17661a56175b794b1932173b162b7819731a6218621762132a0b29696756175b384957487a384a392a32173975395439143a07287a175a19671a4715471a3715371437170317621)) = box27686_29_gram2652_run0 := by decide +kernel

private def box27686_29_gram2652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2652_run0.bind (run row27686Orientation.signs 9 0xb781b761762161b881b6b17661a56175b794))).map Grid.toRows)
private def box27686_29_gram2652_run32 : Option (Grid 12) := box27686_29_gram2652_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2652_run32_eq : (box27686_29_gram2652_run0.bind (run row27686Orientation.signs 9 0xb781b761762161b881b6b17661a56175b794)) = box27686_29_gram2652_run32 := by decide +kernel

private theorem box27686_29_gram2652_run : box27686_29_gram2650_right.bind (run row27686Orientation.signs 41 0xb781b761762161b881b6b17661a56175b794b1932173b162b7819731a6218621762132a0b29696756175b384957487a384a392a32173975395439143a07287a175a19671a4715471a3715371437170317621) = box27686_29_gram2652_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb781b761762161b881b6b17661a56175b794b1932173b162b7819731a6218621762132a0b29696756175b384957487a384a392a32173975395439143a07287a175a19671a4715471a3715371437170317621 box27686_29_gram2652_run0_eq (box27686_29_gram2652_run32_eq)

def box27686_29_gram2652 : Tree 12 := .close 41 0xb781b761762161b881b6b17661a56175b794b1932173b162b7819731a6218621762132a0b29696756175b384957487a384a392a32173975395439143a07287a175a19671a4715471a3715371437170317621
private theorem box27686_29_gram2652_checked : box27686_29_gram2652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2650_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2652_run (by decide +kernel)

def box27686_29_gram2650 : Tree 12 := .split 27 0x32a0a05186219540914061a5a273827381732173507370515031a6219143537132a061a595748573507387a175a154a182a1a031a621 1 7 (-45873244227345) box27686_29_gram2651 box27686_29_gram2652
private theorem box27686_29_gram2650_checked : box27686_29_gram2650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2649_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2650_run box27686_29_gram2650_left_eq box27686_29_gram2650_right_eq box27686_29_gram2651_checked box27686_29_gram2652_checked

private def box27686_29_gram2653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2649_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a62132a0914021a761a5b794b384b18497a390a3b193a27381732173914387a15371a031403132a0a94084a743a787a390a3a273817387a175a1a471a371a031a621))).map Grid.toRows)
private def box27686_29_gram2653_run0 : Option (Grid 12) := box27686_29_gram2653_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2653_run0_eq : (box27686_29_gram2649_right.bind (run row27686Orientation.signs 32 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a62132a0914021a761a5b794b384b18497a390a3b193a27381732173914387a15371a031403132a0a94084a743a787a390a3a273817387a175a1a471a371a031a621)) = box27686_29_gram2653_run0 := by decide +kernel

private def box27686_29_gram2653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2653_run0.bind (run row27686Orientation.signs 17 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a621))).map Grid.toRows)
private def box27686_29_gram2653_run32 : Option (Grid 12) := box27686_29_gram2653_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2653_run32_eq : (box27686_29_gram2653_run0.bind (run row27686Orientation.signs 17 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a621)) = box27686_29_gram2653_run32 := by decide +kernel

private theorem box27686_29_gram2653_run : box27686_29_gram2649_right.bind (run row27686Orientation.signs 49 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a62132a0914021a761a5b794b384b18497a390a3b193a27381732173914387a15371a031403132a0a94084a743a787a390a3a273817387a175a1a471a371a031a621) = box27686_29_gram2653_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a62132a0914021a761a5b794b384b18497a390a3b193a27381732173914387a15371a031403132a0a94084a743a787a390a3a273817387a175a1a471a371a031a621 box27686_29_gram2653_run0_eq (box27686_29_gram2653_run32_eq)

def box27686_29_gram2653 : Tree 12 := .close 49 0x81b6b176b173b781b7618621762121a761a5b175b193b573a27382732173b781a62132a0914021a761a5b794b384b18497a390a3b193a27381732173914387a15371a031403132a0a94084a743a787a390a3a273817387a175a1a471a371a031a621
private theorem box27686_29_gram2653_checked : box27686_29_gram2653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2649_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2653_run (by decide +kernel)

def box27686_29_gram2649 : Tree 12 := .split 17 0x32a0a940b38484a7a27381732173a07387a1403132a043a787a3a072a37143717031 1 10 (147453632121714) box27686_29_gram2650 box27686_29_gram2653
private theorem box27686_29_gram2649_checked : box27686_29_gram2649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2648_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2649_run box27686_29_gram2649_left_eq box27686_29_gram2649_right_eq box27686_29_gram2650_checked box27686_29_gram2653_checked

private def box27686_29_gram2654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2648_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273403132a087a3a273a073a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2654_run0 : Option (Grid 12) := box27686_29_gram2654_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2654_run0_eq : (box27686_29_gram2648_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273403132a087a3a273a073a072a37143717031)) = box27686_29_gram2654_run0 := by decide +kernel

private theorem box27686_29_gram2654_run : box27686_29_gram2648_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273403132a087a3a273a073a072a37143717031) = box27686_29_gram2654_run0 :=
  box27686_29_gram2654_run0_eq

private def box27686_29_gram2654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2654_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2654_left : Option (Grid 12) := box27686_29_gram2654_leftRows.map Grid.ofRows
private theorem box27686_29_gram2654_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2654_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2654_left := by decide +kernel

private def box27686_29_gram2654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2654_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2654_right : Option (Grid 12) := box27686_29_gram2654_rightRows.map Grid.ofRows
private theorem box27686_29_gram2654_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2654_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2654_right := by decide +kernel

private def box27686_29_gram2655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2654_left.bind (run row27686Orientation.signs 20 0x61a5a621862132a0954061a590a382738173a0515031537195748573507387a175a154a182a1a621))).map Grid.toRows)
private def box27686_29_gram2655_run0 : Option (Grid 12) := box27686_29_gram2655_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2655_run0_eq : (box27686_29_gram2654_left.bind (run row27686Orientation.signs 20 0x61a5a621862132a0954061a590a382738173a0515031537195748573507387a175a154a182a1a621)) = box27686_29_gram2655_run0 := by decide +kernel

private theorem box27686_29_gram2655_run : box27686_29_gram2654_left.bind (run row27686Orientation.signs 20 0x61a5a621862132a0954061a590a382738173a0515031537195748573507387a175a154a182a1a621) = box27686_29_gram2655_run0 :=
  box27686_29_gram2655_run0_eq

private def box27686_29_gram2655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2655_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2655_left : Option (Grid 12) := box27686_29_gram2655_leftRows.map Grid.ofRows
private theorem box27686_29_gram2655_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2655_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2655_left := by decide +kernel

private def box27686_29_gram2655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2655_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2655_right : Option (Grid 12) := box27686_29_gram2655_rightRows.map Grid.ofRows
private theorem box27686_29_gram2655_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2655_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2655_right := by decide +kernel

private def box27686_29_gram2656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2655_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_29_gram2656_run0 : Option (Grid 12) := box27686_29_gram2656_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2656_run0_eq : (box27686_29_gram2655_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621)) = box27686_29_gram2656_run0 := by decide +kernel

private def box27686_29_gram2656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2656_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_29_gram2656_run32 : Option (Grid 12) := box27686_29_gram2656_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2656_run32_eq : (box27686_29_gram2656_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_29_gram2656_run32 := by decide +kernel

private theorem box27686_29_gram2656_run : box27686_29_gram2655_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621) = box27686_29_gram2656_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621 box27686_29_gram2656_run0_eq (box27686_29_gram2656_run32_eq)

def box27686_29_gram2656 : Tree 12 := .close 37 0x63b996b8b39898b6637598a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621
private theorem box27686_29_gram2656_checked : box27686_29_gram2656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2655_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2656_run (by decide +kernel)

private def box27686_29_gram2657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2655_right.bind (run row27686Orientation.signs 32 0xb162b132b281b371b261b296b1766175b794b193827381732173b162b78196719731762192a032a06175b38487a384a3b193a27321739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2657_run0 : Option (Grid 12) := box27686_29_gram2657_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2657_run0_eq : (box27686_29_gram2655_right.bind (run row27686Orientation.signs 32 0xb162b132b281b371b261b296b1766175b794b193827381732173b162b78196719731762192a032a06175b38487a384a3b193a27321739143a07275a1a471a371437170317621)) = box27686_29_gram2657_run0 := by decide +kernel

private def box27686_29_gram2657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2657_run0.bind (run row27686Orientation.signs 3 0xb162b132b281))).map Grid.toRows)
private def box27686_29_gram2657_run32 : Option (Grid 12) := box27686_29_gram2657_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2657_run32_eq : (box27686_29_gram2657_run0.bind (run row27686Orientation.signs 3 0xb162b132b281)) = box27686_29_gram2657_run32 := by decide +kernel

private theorem box27686_29_gram2657_run : box27686_29_gram2655_right.bind (run row27686Orientation.signs 35 0xb162b132b281b371b261b296b1766175b794b193827381732173b162b78196719731762192a032a06175b38487a384a3b193a27321739143a07275a1a471a371437170317621) = box27686_29_gram2657_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb162b132b281b371b261b296b1766175b794b193827381732173b162b78196719731762192a032a06175b38487a384a3b193a27321739143a07275a1a471a371437170317621 box27686_29_gram2657_run0_eq (box27686_29_gram2657_run32_eq)

def box27686_29_gram2657 : Tree 12 := .close 35 0xb162b132b281b371b261b296b1766175b794b193827381732173b162b78196719731762192a032a06175b38487a384a3b193a27321739143a07275a1a471a371437170317621
private theorem box27686_29_gram2657_checked : box27686_29_gram2657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2655_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2657_run (by decide +kernel)

def box27686_29_gram2655 : Tree 12 := .split 20 0x61a5a621862132a0954061a590a382738173a0515031537195748573507387a175a154a182a1a621 1 7 (-45873244227345) box27686_29_gram2656 box27686_29_gram2657
private theorem box27686_29_gram2655_checked : box27686_29_gram2655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2654_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2655_run box27686_29_gram2655_left_eq box27686_29_gram2655_right_eq box27686_29_gram2656_checked box27686_29_gram2657_checked

private def box27686_29_gram2658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2654_right.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a2738273817321739753954391435371a0314031a62132a0a940954043a721a761a5957487a390a3a273507387a175a154a1a471a371a031a621))).map Grid.toRows)
private def box27686_29_gram2658_run0 : Option (Grid 12) := box27686_29_gram2658_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2658_run0_eq : (box27686_29_gram2654_right.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a2738273817321739753954391435371a0314031a62132a0a940954043a721a761a5957487a390a3a273507387a175a154a1a471a371a031a621)) = box27686_29_gram2658_run0 := by decide +kernel

private def box27686_29_gram2658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2658_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a7))).map Grid.toRows)
private def box27686_29_gram2658_run32 : Option (Grid 12) := box27686_29_gram2658_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2658_run32_eq : (box27686_29_gram2658_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a7)) = box27686_29_gram2658_run32 := by decide +kernel

private def box27686_29_gram2658_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2658_run32.bind (run row27686Orientation.signs 9 0x76535362763263b996b8b39898b696a398a2))).map Grid.toRows)
private def box27686_29_gram2658_run64 : Option (Grid 12) := box27686_29_gram2658_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2658_run64_eq : (box27686_29_gram2658_run32.bind (run row27686Orientation.signs 9 0x76535362763263b996b8b39898b696a398a2)) = box27686_29_gram2658_run64 := by decide +kernel

private theorem box27686_29_gram2658_run : box27686_29_gram2654_right.bind (run row27686Orientation.signs 73 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a2738273817321739753954391435371a0314031a62132a0a940954043a721a761a5957487a390a3a273507387a175a154a1a471a371a031a621) = box27686_29_gram2658_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a2738273817321739753954391435371a0314031a62132a0a940954043a721a761a5957487a390a3a273507387a175a154a1a471a371a031a621 box27686_29_gram2658_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a7 box27686_29_gram2658_run32_eq (box27686_29_gram2658_run64_eq))

def box27686_29_gram2658 : Tree 12 := .close 73 0x76535362763263b996b8b39898b696a398a26371a62186217621632192a032a0a94086b921a798b661a592a390a3a27382735273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a2738273817321739753954391435371a0314031a62132a0a940954043a721a761a5957487a390a3a273507387a175a154a1a471a371a031a621
private theorem box27686_29_gram2658_checked : box27686_29_gram2658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2654_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2658_run (by decide +kernel)

def box27686_29_gram2654 : Tree 12 := .split 13 0x217332a0a940a273403132a087a3a273a073a072a37143717031 1 10 (147453632121714) box27686_29_gram2655 box27686_29_gram2658
private theorem box27686_29_gram2654_checked : box27686_29_gram2654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2648_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2654_run box27686_29_gram2654_left_eq box27686_29_gram2654_right_eq box27686_29_gram2655_checked box27686_29_gram2658_checked

def box27686_29_gram2648 : Tree 12 := .split 1 0xa471 3 7 (50748420181868) box27686_29_gram2649 box27686_29_gram2654
private theorem box27686_29_gram2648_checked : box27686_29_gram2648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2647_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2648_run box27686_29_gram2648_left_eq box27686_29_gram2648_right_eq box27686_29_gram2649_checked box27686_29_gram2654_checked

private def box27686_29_gram2659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2647_right.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a273527321739143605287a180a1647153715341a03150314031762132a097402130321084a743a781a721a787a375a3b783a273a07287a1a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_29_gram2659_run0 : Option (Grid 12) := box27686_29_gram2659_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2659_run0_eq : (box27686_29_gram2647_right.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a273527321739143605287a180a1647153715341a03150314031762132a097402130321084a743a781a721a787a375a3b783a273a07287a1a4715471a3715371437175417031)) = box27686_29_gram2659_run0 := by decide +kernel

private def box27686_29_gram2659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2659_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a27352732173))).map Grid.toRows)
private def box27686_29_gram2659_run32 : Option (Grid 12) := box27686_29_gram2659_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2659_run32_eq : (box27686_29_gram2659_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a27352732173)) = box27686_29_gram2659_run32 := by decide +kernel

private def box27686_29_gram2659_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2659_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184))).map Grid.toRows)
private def box27686_29_gram2659_run64 : Option (Grid 12) := box27686_29_gram2659_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2659_run64_eq : (box27686_29_gram2659_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184)) = box27686_29_gram2659_run64 := by decide +kernel

private def box27686_29_gram2659_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2659_run64.bind (run row27686Orientation.signs 31 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b490))).map Grid.toRows)
private def box27686_29_gram2659_run96 : Option (Grid 12) := box27686_29_gram2659_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2659_run96_eq : (box27686_29_gram2659_run64.bind (run row27686Orientation.signs 31 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b490)) = box27686_29_gram2659_run96 := by decide +kernel

private theorem box27686_29_gram2659_run : box27686_29_gram2647_right.bind (run row27686Orientation.signs 127 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a273527321739143605287a180a1647153715341a03150314031762132a097402130321084a743a781a721a787a375a3b783a273a07287a1a4715471a3715371437175417031) = box27686_29_gram2659_run96 :=
  run_from_eq row27686Orientation.signs 32 95 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a273527321739143605287a180a1647153715341a03150314031762132a097402130321084a743a781a721a787a375a3b783a273a07287a1a4715471a3715371437175417031 box27686_29_gram2659_run0_eq (run_from_eq row27686Orientation.signs 32 63 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a27352732173 box27686_29_gram2659_run32_eq (run_from_eq row27686Orientation.signs 32 31 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184 box27686_29_gram2659_run64_eq (box27686_29_gram2659_run96_eq)))

def box27686_29_gram2659 : Tree 12 := .close 127 0xb763b753b562b3626352b3427632b781b281b261632163b952b6b176b375b1756175b765b265b764b593b193b283827352732173b342763282a1b781b4909640954063b942a781a721a76475b175b265b065b794b38497a390a3b593b493b781b571647153715031762142a032a0a9409640954064756175b794b384b184957475a390a3b493b193b083a27352732173975395436352605287a1647153715031762132a06450a94084a781a76175b384957475a380a350a3a273527321739143605287a180a1647153715341a03150314031762132a097402130321084a743a781a721a787a375a3b783a273a07287a1a4715471a3715371437175417031
private theorem box27686_29_gram2659_checked : box27686_29_gram2659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2647_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2659_run (by decide +kernel)

def box27686_29_gram2647 : Tree 12 := .split 4 0x61a543a754a1a471 1 7 (-40357871039510) box27686_29_gram2648 box27686_29_gram2659
private theorem box27686_29_gram2647_checked : box27686_29_gram2647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2646_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2647_run box27686_29_gram2647_left_eq box27686_29_gram2647_right_eq box27686_29_gram2648_checked box27686_29_gram2659_checked

private def box27686_29_gram2660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2646_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a350a3b193a2739143a07287a1a471a37153715341a03170314031762132a0a940b3a884a743a781a761a587a375a371a321a3a27387a154a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram2660_run0 : Option (Grid 12) := box27686_29_gram2660_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2660_run0_eq : (box27686_29_gram2646_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a350a3b193a2739143a07287a1a471a37153715341a03170314031762132a0a940b3a884a743a781a761a587a375a371a321a3a27387a154a1a471a371a031)) = box27686_29_gram2660_run0 := by decide +kernel

private def box27686_29_gram2660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2660_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a3))).map Grid.toRows)
private def box27686_29_gram2660_run32 : Option (Grid 12) := box27686_29_gram2660_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2660_run32_eq : (box27686_29_gram2660_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a3)) = box27686_29_gram2660_run32 := by decide +kernel

private def box27686_29_gram2660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2660_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143))).map Grid.toRows)
private def box27686_29_gram2660_run64 : Option (Grid 12) := box27686_29_gram2660_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2660_run64_eq : (box27686_29_gram2660_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143)) = box27686_29_gram2660_run64 := by decide +kernel

private def box27686_29_gram2660_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2660_run64.bind (run row27686Orientation.signs 5 0x21b6b17661a5b294b264))).map Grid.toRows)
private def box27686_29_gram2660_run96 : Option (Grid 12) := box27686_29_gram2660_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2660_run96_eq : (box27686_29_gram2660_run64.bind (run row27686Orientation.signs 5 0x21b6b17661a5b294b264)) = box27686_29_gram2660_run96 := by decide +kernel

private theorem box27686_29_gram2660_run : box27686_29_gram2646_right.bind (run row27686Orientation.signs 101 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a350a3b193a2739143a07287a1a471a37153715341a03170314031762132a0a940b3a884a743a781a761a587a375a371a321a3a27387a154a1a471a371a031) = box27686_29_gram2660_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a350a3b193a2739143a07287a1a471a37153715341a03170314031762132a0a940b3a884a743a781a761a587a375a371a321a3a27387a154a1a471a371a031 box27686_29_gram2660_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a3 box27686_29_gram2660_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143 box27686_29_gram2660_run64_eq (box27686_29_gram2660_run96_eq)))

def box27686_29_gram2660 : Tree 12 := .close 101 0x21b6b17661a5b294b26492a321a3a273b173a132b781b761a6217621a32142a032a0b490a94042a781a721a761a56475b175b384b08487a375a321a390a3b493b193b083b573a2739143a072a13287a164a180a1b781a4716471a3717051a03150314031a6217621a940321084a743a781a721a76175b794b384b18497a387a375a391a371a321a390a380a350a3b193a2739143a07287a1a471a37153715341a03170314031762132a0a940b3a884a743a781a761a587a375a371a321a3a27387a154a1a471a371a031
private theorem box27686_29_gram2660_checked : box27686_29_gram2660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2646_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2660_run (by decide +kernel)

def box27686_29_gram2646 : Tree 12 := .split 16 0xa65376536352527332a075a3a27363725371321075a32173a072a37170312130 1 10 (153078703905422) box27686_29_gram2647 box27686_29_gram2660
theorem box27686_29_gram2646_checked : box27686_29_gram2646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2645_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2646_run box27686_29_gram2646_left_eq box27686_29_gram2646_right_eq box27686_29_gram2647_checked box27686_29_gram2660_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
