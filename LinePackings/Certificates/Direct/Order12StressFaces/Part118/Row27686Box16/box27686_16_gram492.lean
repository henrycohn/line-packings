module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram488_right.bind (run row27686Orientation.signs 7 0x43a7217375a1a371213032102173))).map Grid.toRows)
private def box27686_16_gram492_run0 : Option (Grid 12) := box27686_16_gram492_run0Rows.map Grid.ofRows
private theorem box27686_16_gram492_run0_eq : (box27686_16_gram488_right.bind (run row27686Orientation.signs 7 0x43a7217375a1a371213032102173)) = box27686_16_gram492_run0 := by decide +kernel

private theorem box27686_16_gram492_run : box27686_16_gram488_right.bind (run row27686Orientation.signs 7 0x43a7217375a1a371213032102173) = box27686_16_gram492_run0 :=
  box27686_16_gram492_run0_eq

private def box27686_16_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram492_run0 0 0 1 7 (-50125756791552) false).map Grid.toRows)
private def box27686_16_gram492_left : Option (Grid 12) := box27686_16_gram492_leftRows.map Grid.ofRows
private theorem box27686_16_gram492_left_eq : splitChild? row27686Orientation.signs box27686_16_gram492_run0 0 0 1 7 (-50125756791552) false = box27686_16_gram492_left := by decide +kernel

private def box27686_16_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram492_run0 0 0 1 7 (-50125756791552) true).map Grid.toRows)
private def box27686_16_gram492_right : Option (Grid 12) := box27686_16_gram492_rightRows.map Grid.ofRows
private theorem box27686_16_gram492_right_eq : splitChild? row27686Orientation.signs box27686_16_gram492_run0 0 0 1 7 (-50125756791552) true = box27686_16_gram492_right := by decide +kernel

private def box27686_16_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram492_left.bind (run row27686Orientation.signs 7 0xa94176536372a471632192303210))).map Grid.toRows)
private def box27686_16_gram493_run0 : Option (Grid 12) := box27686_16_gram493_run0Rows.map Grid.ofRows
private theorem box27686_16_gram493_run0_eq : (box27686_16_gram492_left.bind (run row27686Orientation.signs 7 0xa94176536372a471632192303210)) = box27686_16_gram493_run0 := by decide +kernel

private theorem box27686_16_gram493_run : box27686_16_gram492_left.bind (run row27686Orientation.signs 7 0xa94176536372a471632192303210) = box27686_16_gram493_run0 :=
  box27686_16_gram493_run0_eq

private def box27686_16_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram493_run0 0 0 1 10 (130310013157790) false).map Grid.toRows)
private def box27686_16_gram493_left : Option (Grid 12) := box27686_16_gram493_leftRows.map Grid.ofRows
private theorem box27686_16_gram493_left_eq : splitChild? row27686Orientation.signs box27686_16_gram493_run0 0 0 1 10 (130310013157790) false = box27686_16_gram493_left := by decide +kernel

private def box27686_16_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram493_run0 0 0 1 10 (130310013157790) true).map Grid.toRows)
private def box27686_16_gram493_right : Option (Grid 12) := box27686_16_gram493_rightRows.map Grid.ofRows
private theorem box27686_16_gram493_right_eq : splitChild? row27686Orientation.signs box27686_16_gram493_run0 0 0 1 10 (130310013157790) true = box27686_16_gram493_right := by decide +kernel

private def box27686_16_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram493_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_16_gram494_run0 : Option (Grid 12) := box27686_16_gram494_run0Rows.map Grid.ofRows
private theorem box27686_16_gram494_run0_eq : (box27686_16_gram493_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_16_gram494_run0 := by decide +kernel

private theorem box27686_16_gram494_run : box27686_16_gram493_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_16_gram494_run0 :=
  box27686_16_gram494_run0_eq

private def box27686_16_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram494_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram494_left : Option (Grid 12) := box27686_16_gram494_leftRows.map Grid.ofRows
private theorem box27686_16_gram494_left_eq : splitChild? row27686Orientation.signs box27686_16_gram494_run0 0 0 3 7 (3991214769448) false = box27686_16_gram494_left := by decide +kernel

private def box27686_16_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram494_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram494_right : Option (Grid 12) := box27686_16_gram494_rightRows.map Grid.ofRows
private theorem box27686_16_gram494_right_eq : splitChild? row27686Orientation.signs box27686_16_gram494_run0 0 0 3 7 (3991214769448) true = box27686_16_gram494_right := by decide +kernel

private def box27686_16_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram494_left.bind (run row27686Orientation.signs 32 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5a6212130321061a59574a27321737032a6212130321061a5a6212130321061a58573a27321735471537140312130321087a375a321739143a371537143719731))).map Grid.toRows)
private def box27686_16_gram495_run0 : Option (Grid 12) := box27686_16_gram495_run0Rows.map Grid.ofRows
private theorem box27686_16_gram495_run0_eq : (box27686_16_gram494_left.bind (run row27686Orientation.signs 32 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5a6212130321061a59574a27321737032a6212130321061a5a6212130321061a58573a27321735471537140312130321087a375a321739143a371537143719731)) = box27686_16_gram495_run0 := by decide +kernel

private def box27686_16_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram495_run0.bind (run row27686Orientation.signs 19 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5))).map Grid.toRows)
private def box27686_16_gram495_run32 : Option (Grid 12) := box27686_16_gram495_run32Rows.map Grid.ofRows
private theorem box27686_16_gram495_run32_eq : (box27686_16_gram495_run0.bind (run row27686Orientation.signs 19 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5)) = box27686_16_gram495_run32 := by decide +kernel

private theorem box27686_16_gram495_run : box27686_16_gram494_left.bind (run row27686Orientation.signs 51 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5a6212130321061a59574a27321737032a6212130321061a5a6212130321061a58573a27321735471537140312130321087a375a321739143a371537143719731) = box27686_16_gram495_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5a6212130321061a59574a27321737032a6212130321061a5a6212130321061a58573a27321735471537140312130321087a375a321739143a371537143719731 box27686_16_gram495_run0_eq (box27686_16_gram495_run32_eq)

private def box27686_16_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram495_run32 0 0 1 7 (-59265527338491) false).map Grid.toRows)
private def box27686_16_gram495_left : Option (Grid 12) := box27686_16_gram495_leftRows.map Grid.ofRows
private theorem box27686_16_gram495_left_eq : splitChild? row27686Orientation.signs box27686_16_gram495_run32 0 0 1 7 (-59265527338491) false = box27686_16_gram495_left := by decide +kernel

private def box27686_16_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram495_run32 0 0 1 7 (-59265527338491) true).map Grid.toRows)
private def box27686_16_gram495_right : Option (Grid 12) := box27686_16_gram495_rightRows.map Grid.ofRows
private theorem box27686_16_gram495_right_eq : splitChild? row27686Orientation.signs box27686_16_gram495_run32 0 0 1 7 (-59265527338491) true = box27686_16_gram495_right := by decide +kernel

private def box27686_16_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram495_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a582a390a3a98385738273817385715371a6216021a9409840961084a798b661a587a375a380a38493a273a0738073985395439143607275a1a4715471a371537143717031a6218621762160219610))).map Grid.toRows)
private def box27686_16_gram496_run0 : Option (Grid 12) := box27686_16_gram496_run0Rows.map Grid.ofRows
private theorem box27686_16_gram496_run0_eq : (box27686_16_gram495_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a582a390a3a98385738273817385715371a6216021a9409840961084a798b661a587a375a380a38493a273a0738073985395439143607275a1a4715471a371537143717031a6218621762160219610)) = box27686_16_gram496_run0 := by decide +kernel

private def box27686_16_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram496_run0.bind (run row27686Orientation.signs 14 0x8621619086b996b898b686a561a582a390a3a9838573827381738571))).map Grid.toRows)
private def box27686_16_gram496_run32 : Option (Grid 12) := box27686_16_gram496_run32Rows.map Grid.ofRows
private theorem box27686_16_gram496_run32_eq : (box27686_16_gram496_run0.bind (run row27686Orientation.signs 14 0x8621619086b996b898b686a561a582a390a3a9838573827381738571)) = box27686_16_gram496_run32 := by decide +kernel

private theorem box27686_16_gram496_run : box27686_16_gram495_left.bind (run row27686Orientation.signs 46 0x8621619086b996b898b686a561a582a390a3a98385738273817385715371a6216021a9409840961084a798b661a587a375a380a38493a273a0738073985395439143607275a1a4715471a371537143717031a6218621762160219610) = box27686_16_gram496_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8621619086b996b898b686a561a582a390a3a98385738273817385715371a6216021a9409840961084a798b661a587a375a380a38493a273a0738073985395439143607275a1a4715471a371537143717031a6218621762160219610 box27686_16_gram496_run0_eq (box27686_16_gram496_run32_eq)

def box27686_16_gram496 : Tree 12 := .close 46 0x8621619086b996b898b686a561a582a390a3a98385738273817385715371a6216021a9409840961084a798b661a587a375a380a38493a273a0738073985395439143607275a1a4715471a371537143717031a6218621762160219610
private theorem box27686_16_gram496_checked : box27686_16_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram495_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram496_run (by decide +kernel)

private def box27686_16_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram495_right.bind (run row27686Orientation.signs 31 0x6321613063b996b8b39898b6617598539543867185715471537176216021213096103210617587a375a32173914360727632a37163715371437170317621))).map Grid.toRows)
private def box27686_16_gram497_run0 : Option (Grid 12) := box27686_16_gram497_run0Rows.map Grid.ofRows
private theorem box27686_16_gram497_run0_eq : (box27686_16_gram495_right.bind (run row27686Orientation.signs 31 0x6321613063b996b8b39898b6617598539543867185715471537176216021213096103210617587a375a32173914360727632a37163715371437170317621)) = box27686_16_gram497_run0 := by decide +kernel

private theorem box27686_16_gram497_run : box27686_16_gram495_right.bind (run row27686Orientation.signs 31 0x6321613063b996b8b39898b6617598539543867185715471537176216021213096103210617587a375a32173914360727632a37163715371437170317621) = box27686_16_gram497_run0 :=
  box27686_16_gram497_run0_eq

def box27686_16_gram497 : Tree 12 := .close 31 0x6321613063b996b8b39898b6617598539543867185715471537176216021213096103210617587a375a32173914360727632a37163715371437170317621
private theorem box27686_16_gram497_checked : box27686_16_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram495_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram497_run (by decide +kernel)

def box27686_16_gram495 : Tree 12 := .split 51 0x98b661a5a273a621862121309610321061a5a273827321736072a621762160212130321061a5a6212130321061a59574a27321737032a6212130321061a5a6212130321061a58573a27321735471537140312130321087a375a321739143a371537143719731 1 7 (-59265527338491) box27686_16_gram496 box27686_16_gram497
private theorem box27686_16_gram495_checked : box27686_16_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram494_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram495_run box27686_16_gram495_left_eq box27686_16_gram495_right_eq box27686_16_gram496_checked box27686_16_gram497_checked

private def box27686_16_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram494_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a6212130321061a52173a62161a5a6212130321061a5a27321737032a6212130321061a59574a273217397402130321075a35471537140312130321087a32173a37143717031))).map Grid.toRows)
private def box27686_16_gram498_run0 : Option (Grid 12) := box27686_16_gram498_run0Rows.map Grid.ofRows
private theorem box27686_16_gram498_run0_eq : (box27686_16_gram494_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a6212130321061a52173a62161a5a6212130321061a5a27321737032a6212130321061a59574a273217397402130321075a35471537140312130321087a32173a37143717031)) = box27686_16_gram498_run0 := by decide +kernel

private def box27686_16_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram498_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62121303210))).map Grid.toRows)
private def box27686_16_gram498_run32 : Option (Grid 12) := box27686_16_gram498_run32Rows.map Grid.ofRows
private theorem box27686_16_gram498_run32_eq : (box27686_16_gram498_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62121303210)) = box27686_16_gram498_run32 := by decide +kernel

private theorem box27686_16_gram498_run : box27686_16_gram494_right.bind (run row27686Orientation.signs 38 0x61a5a62161a5a6212130321061a52173a62161a5a6212130321061a5a27321737032a6212130321061a59574a273217397402130321075a35471537140312130321087a32173a37143717031) = box27686_16_gram498_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a6212130321061a52173a62161a5a6212130321061a5a27321737032a6212130321061a59574a273217397402130321075a35471537140312130321087a32173a37143717031 box27686_16_gram498_run0_eq (box27686_16_gram498_run32_eq)

private def box27686_16_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram498_run32 0 0 1 7 (-59265527338491) false).map Grid.toRows)
private def box27686_16_gram498_left : Option (Grid 12) := box27686_16_gram498_leftRows.map Grid.ofRows
private theorem box27686_16_gram498_left_eq : splitChild? row27686Orientation.signs box27686_16_gram498_run32 0 0 1 7 (-59265527338491) false = box27686_16_gram498_left := by decide +kernel

private def box27686_16_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram498_run32 0 0 1 7 (-59265527338491) true).map Grid.toRows)
private def box27686_16_gram498_right : Option (Grid 12) := box27686_16_gram498_rightRows.map Grid.ofRows
private theorem box27686_16_gram498_right_eq : splitChild? row27686Orientation.signs box27686_16_gram498_run32 0 0 1 7 (-59265527338491) true = box27686_16_gram498_right := by decide +kernel

private def box27686_16_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram498_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a582a390a3a983857382738173967197419731a621a940984084a787a375a380a38493a273a073807398539543914360728571a4715471a37153714371703176216021))).map Grid.toRows)
private def box27686_16_gram499_run0 : Option (Grid 12) := box27686_16_gram499_run0Rows.map Grid.ofRows
private theorem box27686_16_gram499_run0_eq : (box27686_16_gram498_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a582a390a3a983857382738173967197419731a621a940984084a787a375a380a38493a273a073807398539543914360728571a4715471a37153714371703176216021)) = box27686_16_gram499_run0 := by decide +kernel

private def box27686_16_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram499_run0.bind (run row27686Orientation.signs 8 0x8621619086b996b898b686a561a582a3))).map Grid.toRows)
private def box27686_16_gram499_run32 : Option (Grid 12) := box27686_16_gram499_run32Rows.map Grid.ofRows
private theorem box27686_16_gram499_run32_eq : (box27686_16_gram499_run0.bind (run row27686Orientation.signs 8 0x8621619086b996b898b686a561a582a3)) = box27686_16_gram499_run32 := by decide +kernel

private theorem box27686_16_gram499_run : box27686_16_gram498_left.bind (run row27686Orientation.signs 40 0x8621619086b996b898b686a561a582a390a3a983857382738173967197419731a621a940984084a787a375a380a38493a273a073807398539543914360728571a4715471a37153714371703176216021) = box27686_16_gram499_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8621619086b996b898b686a561a582a390a3a983857382738173967197419731a621a940984084a787a375a380a38493a273a073807398539543914360728571a4715471a37153714371703176216021 box27686_16_gram499_run0_eq (box27686_16_gram499_run32_eq)

def box27686_16_gram499 : Tree 12 := .close 40 0x8621619086b996b898b686a561a582a390a3a983857382738173967197419731a621a940984084a787a375a380a38493a273a073807398539543914360728571a4715471a37153714371703176216021
private theorem box27686_16_gram499_checked : box27686_16_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram499_run (by decide +kernel)

private def box27686_16_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram498_right.bind (run row27686Orientation.signs 32 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a62176216021a940984091402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a18571a4715471a37163715371437170317621))).map Grid.toRows)
private def box27686_16_gram500_run0 : Option (Grid 12) := box27686_16_gram500_run0Rows.map Grid.ofRows
private theorem box27686_16_gram500_run0_eq : (box27686_16_gram498_right.bind (run row27686Orientation.signs 32 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a62176216021a940984091402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a18571a4715471a37163715371437170317621)) = box27686_16_gram500_run0 := by decide +kernel

private def box27686_16_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram500_run0.bind (run row27686Orientation.signs 24 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a621))).map Grid.toRows)
private def box27686_16_gram500_run32 : Option (Grid 12) := box27686_16_gram500_run32Rows.map Grid.ofRows
private theorem box27686_16_gram500_run32_eq : (box27686_16_gram500_run0.bind (run row27686Orientation.signs 24 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a621)) = box27686_16_gram500_run32 := by decide +kernel

private theorem box27686_16_gram500_run : box27686_16_gram498_right.bind (run row27686Orientation.signs 56 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a62176216021a940984091402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a18571a4715471a37163715371437170317621) = box27686_16_gram500_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a62176216021a940984091402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a18571a4715471a37163715371437170317621 box27686_16_gram500_run0_eq (box27686_16_gram500_run32_eq)

def box27686_16_gram500 : Tree 12 := .close 56 0x862161902130321086b996b898b686a561a582a390a3a9838573a273827381732173607296718571537197419731a62176216021a940984091402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a18571a4715471a37163715371437170317621
private theorem box27686_16_gram500_checked : box27686_16_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram498_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram500_run (by decide +kernel)

def box27686_16_gram498 : Tree 12 := .split 38 0x61a5a62161a5a6212130321061a52173a62161a5a6212130321061a5a27321737032a6212130321061a59574a273217397402130321075a35471537140312130321087a32173a37143717031 1 7 (-59265527338491) box27686_16_gram499 box27686_16_gram500
private theorem box27686_16_gram498_checked : box27686_16_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram498_run box27686_16_gram498_left_eq box27686_16_gram498_right_eq box27686_16_gram499_checked box27686_16_gram500_checked

def box27686_16_gram494 : Tree 12 := .split 2 0x87a175a1 3 7 (3991214769448) box27686_16_gram495 box27686_16_gram498
private theorem box27686_16_gram494_checked : box27686_16_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram493_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram494_run box27686_16_gram494_left_eq box27686_16_gram494_right_eq box27686_16_gram495_checked box27686_16_gram498_checked

private def box27686_16_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram493_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_16_gram501_run0 : Option (Grid 12) := box27686_16_gram501_run0Rows.map Grid.ofRows
private theorem box27686_16_gram501_run0_eq : (box27686_16_gram493_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_16_gram501_run0 := by decide +kernel

private theorem box27686_16_gram501_run : box27686_16_gram493_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_16_gram501_run0 :=
  box27686_16_gram501_run0_eq

private def box27686_16_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram501_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram501_left : Option (Grid 12) := box27686_16_gram501_leftRows.map Grid.ofRows
private theorem box27686_16_gram501_left_eq : splitChild? row27686Orientation.signs box27686_16_gram501_run0 0 0 3 7 (3991214769448) false = box27686_16_gram501_left := by decide +kernel

private def box27686_16_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram501_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram501_right : Option (Grid 12) := box27686_16_gram501_rightRows.map Grid.ofRows
private theorem box27686_16_gram501_right_eq : splitChild? row27686Orientation.signs box27686_16_gram501_run0 0 0 3 7 (3991214769448) true = box27686_16_gram501_right := by decide +kernel

private def box27686_16_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram501_left.bind (run row27686Orientation.signs 32 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a6217621632160212130321061a5a273217350737032a6212130321061a52173a6212130321061a575a3a27340312130321087a32173a0739143a371537143717031))).map Grid.toRows)
private def box27686_16_gram502_run0 : Option (Grid 12) := box27686_16_gram502_run0Rows.map Grid.ofRows
private theorem box27686_16_gram502_run0_eq : (box27686_16_gram501_left.bind (run row27686Orientation.signs 32 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a6217621632160212130321061a5a273217350737032a6212130321061a52173a6212130321061a575a3a27340312130321087a32173a0739143a371537143717031)) = box27686_16_gram502_run0 := by decide +kernel

private def box27686_16_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram502_run0.bind (run row27686Orientation.signs 20 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a621))).map Grid.toRows)
private def box27686_16_gram502_run32 : Option (Grid 12) := box27686_16_gram502_run32Rows.map Grid.ofRows
private theorem box27686_16_gram502_run32_eq : (box27686_16_gram502_run0.bind (run row27686Orientation.signs 20 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a621)) = box27686_16_gram502_run32 := by decide +kernel

private theorem box27686_16_gram502_run : box27686_16_gram501_left.bind (run row27686Orientation.signs 52 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a6217621632160212130321061a5a273217350737032a6212130321061a52173a6212130321061a575a3a27340312130321087a32173a0739143a371537143717031) = box27686_16_gram502_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a6217621632160212130321061a5a273217350737032a6212130321061a52173a6212130321061a575a3a27340312130321087a32173a0739143a371537143717031 box27686_16_gram502_run0_eq (box27686_16_gram502_run32_eq)

private def box27686_16_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram502_run32 0 0 1 7 (-59265527338491) false).map Grid.toRows)
private def box27686_16_gram502_left : Option (Grid 12) := box27686_16_gram502_leftRows.map Grid.ofRows
private theorem box27686_16_gram502_left_eq : splitChild? row27686Orientation.signs box27686_16_gram502_run32 0 0 1 7 (-59265527338491) false = box27686_16_gram502_left := by decide +kernel

private def box27686_16_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram502_run32 0 0 1 7 (-59265527338491) true).map Grid.toRows)
private def box27686_16_gram502_right : Option (Grid 12) := box27686_16_gram502_rightRows.map Grid.ofRows
private theorem box27686_16_gram502_right_eq : splitChild? row27686Orientation.signs box27686_16_gram502_run32 0 0 1 7 (-59265527338491) true = box27686_16_gram502_right := by decide +kernel

private def box27686_16_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram502_left.bind (run row27686Orientation.signs 24 0x326563946493527364926321961061a5639492a390a3a983a273a073914360726471a37143714271a62176216021a940))).map Grid.toRows)
private def box27686_16_gram503_run0 : Option (Grid 12) := box27686_16_gram503_run0Rows.map Grid.ofRows
private theorem box27686_16_gram503_run0_eq : (box27686_16_gram502_left.bind (run row27686Orientation.signs 24 0x326563946493527364926321961061a5639492a390a3a983a273a073914360726471a37143714271a62176216021a940)) = box27686_16_gram503_run0 := by decide +kernel

private theorem box27686_16_gram503_run : box27686_16_gram502_left.bind (run row27686Orientation.signs 24 0x326563946493527364926321961061a5639492a390a3a983a273a073914360726471a37143714271a62176216021a940) = box27686_16_gram503_run0 :=
  box27686_16_gram503_run0_eq

def box27686_16_gram503 : Tree 12 := .close 24 0x326563946493527364926321961061a5639492a390a3a983a273a073914360726471a37143714271a62176216021a940
private theorem box27686_16_gram503_checked : box27686_16_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram502_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram503_run (by decide +kernel)

private def box27686_16_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram502_right.bind (run row27686Orientation.signs 10 0x3265639464935273637264716371537143717621))).map Grid.toRows)
private def box27686_16_gram504_run0 : Option (Grid 12) := box27686_16_gram504_run0Rows.map Grid.ofRows
private theorem box27686_16_gram504_run0_eq : (box27686_16_gram502_right.bind (run row27686Orientation.signs 10 0x3265639464935273637264716371537143717621)) = box27686_16_gram504_run0 := by decide +kernel

private theorem box27686_16_gram504_run : box27686_16_gram502_right.bind (run row27686Orientation.signs 10 0x3265639464935273637264716371537143717621) = box27686_16_gram504_run0 :=
  box27686_16_gram504_run0_eq

def box27686_16_gram504 : Tree 12 := .close 10 0x3265639464935273637264716371537143717621
private theorem box27686_16_gram504_checked : box27686_16_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram502_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram504_run (by decide +kernel)

def box27686_16_gram502 : Tree 12 := .split 52 0x98b661a5a27364a164714231a621862121309610321061a5a273827321736072763282a1a051a6217621632160212130321061a5a273217350737032a6212130321061a52173a6212130321061a575a3a27340312130321087a32173a0739143a371537143717031 1 7 (-59265527338491) box27686_16_gram503 box27686_16_gram504
private theorem box27686_16_gram502_checked : box27686_16_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram502_run box27686_16_gram502_left_eq box27686_16_gram502_right_eq box27686_16_gram503_checked box27686_16_gram504_checked

private def box27686_16_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram501_right.bind (run row27686Orientation.signs 32 0x61a57632a6218621632161a5a273827382a1a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a27340312130321043a787a32173a3714371))).map Grid.toRows)
private def box27686_16_gram505_run0 : Option (Grid 12) := box27686_16_gram505_run0Rows.map Grid.ofRows
private theorem box27686_16_gram505_run0_eq : (box27686_16_gram501_right.bind (run row27686Orientation.signs 32 0x61a57632a6218621632161a5a273827382a1a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a27340312130321043a787a32173a3714371)) = box27686_16_gram505_run0 := by decide +kernel

private def box27686_16_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram505_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_16_gram505_run32 : Option (Grid 12) := box27686_16_gram505_run32Rows.map Grid.ofRows
private theorem box27686_16_gram505_run32_eq : (box27686_16_gram505_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_16_gram505_run32 := by decide +kernel

private theorem box27686_16_gram505_run : box27686_16_gram501_right.bind (run row27686Orientation.signs 33 0x61a57632a6218621632161a5a273827382a1a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a27340312130321043a787a32173a3714371) = box27686_16_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a57632a6218621632161a5a273827382a1a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a27340312130321043a787a32173a3714371 box27686_16_gram505_run0_eq (box27686_16_gram505_run32_eq)

private def box27686_16_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram505_run32 0 0 1 7 (-59265527338491) false).map Grid.toRows)
private def box27686_16_gram505_left : Option (Grid 12) := box27686_16_gram505_leftRows.map Grid.ofRows
private theorem box27686_16_gram505_left_eq : splitChild? row27686Orientation.signs box27686_16_gram505_run32 0 0 1 7 (-59265527338491) false = box27686_16_gram505_left := by decide +kernel

private def box27686_16_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram505_run32 0 0 1 7 (-59265527338491) true).map Grid.toRows)
private def box27686_16_gram505_right : Option (Grid 12) := box27686_16_gram505_rightRows.map Grid.ofRows
private theorem box27686_16_gram505_right_eq : splitChild? row27686Orientation.signs box27686_16_gram505_run32 0 0 1 7 (-59265527338491) true = box27686_16_gram505_right := by decide +kernel

private def box27686_16_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram505_left.bind (run row27686Orientation.signs 32 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a384938273a0738073985395439671847154717051974197314031a621a940914084a7957487a375a38573a273a0735073914375a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_16_gram506_run0 : Option (Grid 12) := box27686_16_gram506_run0Rows.map Grid.ofRows
private theorem box27686_16_gram506_run0_eq : (box27686_16_gram505_left.bind (run row27686Orientation.signs 32 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a384938273a0738073985395439671847154717051974197314031a621a940914084a7957487a375a38573a273a0735073914375a1a4715471a3715371437170317621)) = box27686_16_gram506_run0 := by decide +kernel

private def box27686_16_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram506_run0.bind (run row27686Orientation.signs 26 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a38493))).map Grid.toRows)
private def box27686_16_gram506_run32 : Option (Grid 12) := box27686_16_gram506_run32Rows.map Grid.ofRows
private theorem box27686_16_gram506_run32_eq : (box27686_16_gram506_run0.bind (run row27686Orientation.signs 26 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a38493)) = box27686_16_gram506_run32 := by decide +kernel

private theorem box27686_16_gram506_run : box27686_16_gram505_left.bind (run row27686Orientation.signs 58 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a384938273a0738073985395439671847154717051974197314031a621a940914084a7957487a375a38573a273a0735073914375a1a4715471a3715371437170317621) = box27686_16_gram506_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a384938273a0738073985395439671847154717051974197314031a621a940914084a7957487a375a38573a273a0735073914375a1a4715471a3715371437170317621 box27686_16_gram506_run0_eq (box27686_16_gram506_run32_eq)

def box27686_16_gram506 : Tree 12 := .close 58 0x76327691768197619741914086b963b996b8b39898b690a3a9839671a05197415041973186219840914086b998b661a590a384938273a0738073985395439671847154717051974197314031a621a940914084a7957487a375a38573a273a0735073914375a1a4715471a3715371437170317621
private theorem box27686_16_gram506_checked : box27686_16_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram506_run (by decide +kernel)

private def box27686_16_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram505_right.bind (run row27686Orientation.signs 32 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031a62186217621a94091402130321063756175957487a375a38573a27382732173a0739143763287a175a164a1a47164715471a371637153714371973170317621))).map Grid.toRows)
private def box27686_16_gram507_run0 : Option (Grid 12) := box27686_16_gram507_run0Rows.map Grid.ofRows
private theorem box27686_16_gram507_run0_eq : (box27686_16_gram505_right.bind (run row27686Orientation.signs 32 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031a62186217621a94091402130321063756175957487a375a38573a27382732173a0739143763287a175a164a1a47164715471a371637153714371973170317621)) = box27686_16_gram507_run0 := by decide +kernel

private def box27686_16_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram507_run0.bind (run row27686Orientation.signs 32 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031))).map Grid.toRows)
private def box27686_16_gram507_run32 : Option (Grid 12) := box27686_16_gram507_run32Rows.map Grid.ofRows
private theorem box27686_16_gram507_run32_eq : (box27686_16_gram507_run0.bind (run row27686Orientation.signs 32 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031)) = box27686_16_gram507_run32 := by decide +kernel

private def box27686_16_gram507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram507_run32.bind (run row27686Orientation.signs 8 0x4065609490a36493a073a963a653a382))).map Grid.toRows)
private def box27686_16_gram507_run64 : Option (Grid 12) := box27686_16_gram507_run64Rows.map Grid.ofRows
private theorem box27686_16_gram507_run64_eq : (box27686_16_gram507_run32.bind (run row27686Orientation.signs 8 0x4065609490a36493a073a963a653a382)) = box27686_16_gram507_run64 := by decide +kernel

private theorem box27686_16_gram507_run : box27686_16_gram505_right.bind (run row27686Orientation.signs 72 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031a62186217621a94091402130321063756175957487a375a38573a27382732173a0739143763287a175a164a1a47164715471a371637153714371973170317621) = box27686_16_gram507_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031a62186217621a94091402130321063756175957487a375a38573a27382732173a0739143763287a175a164a1a47164715471a371637153714371973170317621 box27686_16_gram507_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031 box27686_16_gram507_run32_eq (box27686_16_gram507_run64_eq))

def box27686_16_gram507 : Tree 12 := .close 72 0x4065609490a36493a073a963a653a382647154718261a05150317621a9402130321086b998b661a56375639475a390a36493a27382732173507398539543637260729671647154715371974197314031a62186217621a94091402130321063756175957487a375a38573a27382732173a0739143763287a175a164a1a47164715471a371637153714371973170317621
private theorem box27686_16_gram507_checked : box27686_16_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram507_run (by decide +kernel)

def box27686_16_gram505 : Tree 12 := .split 33 0x61a57632a6218621632161a5a273827382a1a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a27340312130321043a787a32173a3714371 1 7 (-59265527338491) box27686_16_gram506 box27686_16_gram507
private theorem box27686_16_gram505_checked : box27686_16_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram505_run box27686_16_gram505_left_eq box27686_16_gram505_right_eq box27686_16_gram506_checked box27686_16_gram507_checked

def box27686_16_gram501 : Tree 12 := .split 3 0x87a175a1a471 3 7 (3991214769448) box27686_16_gram502 box27686_16_gram505
private theorem box27686_16_gram501_checked : box27686_16_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram493_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram501_run box27686_16_gram501_left_eq box27686_16_gram501_right_eq box27686_16_gram502_checked box27686_16_gram505_checked

def box27686_16_gram493 : Tree 12 := .split 7 0xa94176536372a471632192303210 1 10 (130310013157790) box27686_16_gram494 box27686_16_gram501
private theorem box27686_16_gram493_checked : box27686_16_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram492_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram493_run box27686_16_gram493_left_eq box27686_16_gram493_right_eq box27686_16_gram494_checked box27686_16_gram501_checked

private def box27686_16_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram492_right.bind (run row27686Orientation.signs 32 0x326563946493527396436372967164714371762164216375617575a391437132a37153714371427142317621732121303210617575a32173615276327132a37153717321632121306320712032105273217376536372607275a153713271703121303210))).map Grid.toRows)
private def box27686_16_gram508_run0 : Option (Grid 12) := box27686_16_gram508_run0Rows.map Grid.ofRows
private theorem box27686_16_gram508_run0_eq : (box27686_16_gram492_right.bind (run row27686Orientation.signs 32 0x326563946493527396436372967164714371762164216375617575a391437132a37153714371427142317621732121303210617575a32173615276327132a37153717321632121306320712032105273217376536372607275a153713271703121303210)) = box27686_16_gram508_run0 := by decide +kernel

private def box27686_16_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram508_run0.bind (run row27686Orientation.signs 18 0x326563946493527396436372967164714371762164216375617575a391437132a3715371))).map Grid.toRows)
private def box27686_16_gram508_run32 : Option (Grid 12) := box27686_16_gram508_run32Rows.map Grid.ofRows
private theorem box27686_16_gram508_run32_eq : (box27686_16_gram508_run0.bind (run row27686Orientation.signs 18 0x326563946493527396436372967164714371762164216375617575a391437132a3715371)) = box27686_16_gram508_run32 := by decide +kernel

private theorem box27686_16_gram508_run : box27686_16_gram492_right.bind (run row27686Orientation.signs 50 0x326563946493527396436372967164714371762164216375617575a391437132a37153714371427142317621732121303210617575a32173615276327132a37153717321632121306320712032105273217376536372607275a153713271703121303210) = box27686_16_gram508_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x326563946493527396436372967164714371762164216375617575a391437132a37153714371427142317621732121303210617575a32173615276327132a37153717321632121306320712032105273217376536372607275a153713271703121303210 box27686_16_gram508_run0_eq (box27686_16_gram508_run32_eq)

def box27686_16_gram508 : Tree 12 := .close 50 0x326563946493527396436372967164714371762164216375617575a391437132a37153714371427142317621732121303210617575a32173615276327132a37153717321632121306320712032105273217376536372607275a153713271703121303210
private theorem box27686_16_gram508_checked : box27686_16_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram508_run (by decide +kernel)

def box27686_16_gram492 : Tree 12 := .split 7 0x43a7217375a1a371213032102173 1 7 (-50125756791552) box27686_16_gram493 box27686_16_gram508
theorem box27686_16_gram492_checked : box27686_16_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram488_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram492_run box27686_16_gram492_left_eq box27686_16_gram492_right_eq box27686_16_gram493_checked box27686_16_gram508_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
