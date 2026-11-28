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
private def box27686_22_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1812_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_22_gram1826_run0 : Option (Grid 12) := box27686_22_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1826_run0_eq : (box27686_22_gram1812_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_22_gram1826_run0 := by decide +kernel

private theorem box27686_22_gram1826_run : box27686_22_gram1812_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_22_gram1826_run0 :=
  box27686_22_gram1826_run0_eq

private def box27686_22_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1826_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1826_left : Option (Grid 12) := box27686_22_gram1826_leftRows.map Grid.ofRows
private theorem box27686_22_gram1826_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1826_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1826_left := by decide +kernel

private def box27686_22_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1826_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1826_right : Option (Grid 12) := box27686_22_gram1826_rightRows.map Grid.ofRows
private theorem box27686_22_gram1826_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1826_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1826_right := by decide +kernel

private def box27686_22_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1826_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031))).map Grid.toRows)
private def box27686_22_gram1827_run0 : Option (Grid 12) := box27686_22_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1827_run0_eq : (box27686_22_gram1826_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031)) = box27686_22_gram1827_run0 := by decide +kernel

private theorem box27686_22_gram1827_run : box27686_22_gram1826_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031) = box27686_22_gram1827_run0 :=
  box27686_22_gram1827_run0_eq

private def box27686_22_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1827_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1827_left : Option (Grid 12) := box27686_22_gram1827_leftRows.map Grid.ofRows
private theorem box27686_22_gram1827_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1827_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1827_left := by decide +kernel

private def box27686_22_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1827_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1827_right : Option (Grid 12) := box27686_22_gram1827_rightRows.map Grid.ofRows
private theorem box27686_22_gram1827_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1827_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1827_right := by decide +kernel

private def box27686_22_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1827_left.bind (run row27686Orientation.signs 5 0x54717051403175a1a471))).map Grid.toRows)
private def box27686_22_gram1828_run0 : Option (Grid 12) := box27686_22_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1828_run0_eq : (box27686_22_gram1827_left.bind (run row27686Orientation.signs 5 0x54717051403175a1a471)) = box27686_22_gram1828_run0 := by decide +kernel

private theorem box27686_22_gram1828_run : box27686_22_gram1827_left.bind (run row27686Orientation.signs 5 0x54717051403175a1a471) = box27686_22_gram1828_run0 :=
  box27686_22_gram1828_run0_eq

private def box27686_22_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1828_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1828_left : Option (Grid 12) := box27686_22_gram1828_leftRows.map Grid.ofRows
private theorem box27686_22_gram1828_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1828_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1828_left := by decide +kernel

private def box27686_22_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1828_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1828_right : Option (Grid 12) := box27686_22_gram1828_rightRows.map Grid.ofRows
private theorem box27686_22_gram1828_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1828_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1828_right := by decide +kernel

private def box27686_22_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1828_left.bind (run row27686Orientation.signs 32 0x976196b898b661a5a67196718621762186b998b661a5a67196718621762186b99675617581939571762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_22_gram1829_run0 : Option (Grid 12) := box27686_22_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1829_run0_eq : (box27686_22_gram1828_left.bind (run row27686Orientation.signs 32 0x976196b898b661a5a67196718621762186b998b661a5a67196718621762186b99675617581939571762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270)) = box27686_22_gram1829_run0 := by decide +kernel

private def box27686_22_gram1829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1829_run0.bind (run row27686Orientation.signs 12 0x976196b898b661a5a67196718621762186b998b661a5a671))).map Grid.toRows)
private def box27686_22_gram1829_run32 : Option (Grid 12) := box27686_22_gram1829_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1829_run32_eq : (box27686_22_gram1829_run0.bind (run row27686Orientation.signs 12 0x976196b898b661a5a67196718621762186b998b661a5a671)) = box27686_22_gram1829_run32 := by decide +kernel

private theorem box27686_22_gram1829_run : box27686_22_gram1828_left.bind (run row27686Orientation.signs 44 0x976196b898b661a5a67196718621762186b998b661a5a67196718621762186b99675617581939571762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270) = box27686_22_gram1829_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x976196b898b661a5a67196718621762186b998b661a5a67196718621762186b99675617581939571762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270 box27686_22_gram1829_run0_eq (box27686_22_gram1829_run32_eq)

def box27686_22_gram1829 : Tree 12 := .close 44 0x976196b898b661a5a67196718621762186b998b661a5a67196718621762186b99675617581939571762198409740213061a582738073a65376539143904363524031327084a743a732a787a352736372a371537170313270
private theorem box27686_22_gram1829_checked : box27686_22_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1828_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1829_run (by decide +kernel)

private def box27686_22_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1828_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a5a27382738073a653765395439143904363529571a051503140313270974084a743a732a787a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1830_run0 : Option (Grid 12) := box27686_22_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1830_run0_eq : (box27686_22_gram1828_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a5a27382738073a653765395439143904363529571a051503140313270974084a743a732a787a3527391436372a3715371437170313270)) = box27686_22_gram1830_run0 := by decide +kernel

private def box27686_22_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1830_run0.bind (run row27686Orientation.signs 20 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a0))).map Grid.toRows)
private def box27686_22_gram1830_run32 : Option (Grid 12) := box27686_22_gram1830_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1830_run32_eq : (box27686_22_gram1830_run0.bind (run row27686Orientation.signs 20 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a0)) = box27686_22_gram1830_run32 := by decide +kernel

private theorem box27686_22_gram1830_run : box27686_22_gram1828_right.bind (run row27686Orientation.signs 52 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a5a27382738073a653765395439143904363529571a051503140313270974084a743a732a787a3527391436372a3715371437170313270) = box27686_22_gram1830_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a5a27382738073a653765395439143904363529571a051503140313270974084a743a732a787a3527391436372a3715371437170313270 box27686_22_gram1830_run0_eq (box27686_22_gram1830_run32_eq)

def box27686_22_gram1830 : Tree 12 := .close 52 0xa283a273a382826186b996b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a5a27382738073a653765395439143904363529571a051503140313270974084a743a732a787a3527391436372a3715371437170313270
private theorem box27686_22_gram1830_checked : box27686_22_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1828_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1830_run (by decide +kernel)

def box27686_22_gram1828 : Tree 12 := .split 5 0x54717051403175a1a471 3 7 (83602503931771) box27686_22_gram1829 box27686_22_gram1830
private theorem box27686_22_gram1828_checked : box27686_22_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1827_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1828_run box27686_22_gram1828_left_eq box27686_22_gram1828_right_eq box27686_22_gram1829_checked box27686_22_gram1830_checked

private def box27686_22_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1827_right.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a9409840213032a761a580a3a351a0515031a6213270632061a5a2738073914364725371705142314031a62132a0213084a743a732a761a5a675a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1831_run0 : Option (Grid 12) := box27686_22_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1831_run0_eq : (box27686_22_gram1827_right.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a9409840213032a761a580a3a351a0515031a6213270632061a5a2738073914364725371705142314031a62132a0213084a743a732a761a5a675a27387a175a1a471a371a051)) = box27686_22_gram1831_run0 := by decide +kernel

private def box27686_22_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1831_run0.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a94098402130))).map Grid.toRows)
private def box27686_22_gram1831_run32 : Option (Grid 12) := box27686_22_gram1831_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1831_run32_eq : (box27686_22_gram1831_run0.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a94098402130)) = box27686_22_gram1831_run32 := by decide +kernel

private def box27686_22_gram1831_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1831_run32.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740))).map Grid.toRows)
private def box27686_22_gram1831_run64 : Option (Grid 12) := box27686_22_gram1831_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1831_run64_eq : (box27686_22_gram1831_run32.bind (run row27686Orientation.signs 32 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740)) = box27686_22_gram1831_run64 := by decide +kernel

private def box27686_22_gram1831_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1831_run64.bind (run row27686Orientation.signs 16 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b193))).map Grid.toRows)
private def box27686_22_gram1831_run96 : Option (Grid 12) := box27686_22_gram1831_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1831_run96_eq : (box27686_22_gram1831_run64.bind (run row27686Orientation.signs 16 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b193)) = box27686_22_gram1831_run96 := by decide +kernel

private theorem box27686_22_gram1831_run : box27686_22_gram1827_right.bind (run row27686Orientation.signs 112 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a9409840213032a761a580a3a351a0515031a6213270632061a5a2738073914364725371705142314031a62132a0213084a743a732a761a5a675a27387a175a1a471a371a051) = box27686_22_gram1831_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a9409840213032a761a580a3a351a0515031a6213270632061a5a2738073914364725371705142314031a62132a0213084a743a732a761a5a675a27387a175a1a471a371a051 box27686_22_gram1831_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a94098402130 box27686_22_gram1831_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740 box27686_22_gram1831_run64_eq (box27686_22_gram1831_run96_eq)))

def box27686_22_gram1831 : Tree 12 := .close 112 0x81b6b176b19386739163b3a2b26163b996b8b7a898b6b764b364ba93b493b19386b963b996b898b6b3a6b162a67196716471a621984086b9b39884a798b661a56375a671876176219840213086b984a798b69671876186217621632132709740213086b998b661a5827370a2a67196718621762132709740213086b961a5a273827370a2a671967176213270974061a5a27370a2a671a6217621a9409840213032a761a580a3a351a0515031a6213270632061a5a2738073914364725371705142314031a62132a0213084a743a732a761a5a675a27387a175a1a471a371a051
private theorem box27686_22_gram1831_checked : box27686_22_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1827_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1831_run (by decide +kernel)

def box27686_22_gram1827 : Tree 12 := .split 10 0x50315371327032a7507375a1a371437197317031 1 10 (150992513048507) box27686_22_gram1828 box27686_22_gram1831
private theorem box27686_22_gram1827_checked : box27686_22_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1826_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1827_run box27686_22_gram1827_left_eq box27686_22_gram1827_right_eq box27686_22_gram1828_checked box27686_22_gram1831_checked

private def box27686_22_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1826_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031))).map Grid.toRows)
private def box27686_22_gram1832_run0 : Option (Grid 12) := box27686_22_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1832_run0_eq : (box27686_22_gram1826_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031)) = box27686_22_gram1832_run0 := by decide +kernel

private theorem box27686_22_gram1832_run : box27686_22_gram1826_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031) = box27686_22_gram1832_run0 :=
  box27686_22_gram1832_run0_eq

private def box27686_22_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1832_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1832_left : Option (Grid 12) := box27686_22_gram1832_leftRows.map Grid.ofRows
private theorem box27686_22_gram1832_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1832_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1832_left := by decide +kernel

private def box27686_22_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1832_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1832_right : Option (Grid 12) := box27686_22_gram1832_rightRows.map Grid.ofRows
private theorem box27686_22_gram1832_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1832_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1832_right := by decide +kernel

private def box27686_22_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1832_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471))).map Grid.toRows)
private def box27686_22_gram1833_run0 : Option (Grid 12) := box27686_22_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1833_run0_eq : (box27686_22_gram1832_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471)) = box27686_22_gram1833_run0 := by decide +kernel

private theorem box27686_22_gram1833_run : box27686_22_gram1832_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471) = box27686_22_gram1833_run0 :=
  box27686_22_gram1833_run0_eq

private def box27686_22_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1833_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1833_left : Option (Grid 12) := box27686_22_gram1833_leftRows.map Grid.ofRows
private theorem box27686_22_gram1833_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1833_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1833_left := by decide +kernel

private def box27686_22_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1833_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1833_right : Option (Grid 12) := box27686_22_gram1833_rightRows.map Grid.ofRows
private theorem box27686_22_gram1833_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1833_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1833_right := by decide +kernel

private def box27686_22_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1833_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a032a0a94097402130321043a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1834_run0 : Option (Grid 12) := box27686_22_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1834_run0_eq : (box27686_22_gram1833_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a032a0a94097402130321043a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a3715371437170313270)) = box27686_22_gram1834_run0 := by decide +kernel

private def box27686_22_gram1834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1834_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a0))).map Grid.toRows)
private def box27686_22_gram1834_run32 : Option (Grid 12) := box27686_22_gram1834_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1834_run32_eq : (box27686_22_gram1834_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a0)) = box27686_22_gram1834_run32 := by decide +kernel

private theorem box27686_22_gram1834_run : box27686_22_gram1833_left.bind (run row27686Orientation.signs 51 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a032a0a94097402130321043a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a3715371437170313270) = box27686_22_gram1834_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a032a0a94097402130321043a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a3715371437170313270 box27686_22_gram1834_run0_eq (box27686_22_gram1834_run32_eq)

def box27686_22_gram1834 : Tree 12 := .close 51 0x826186b996b898b661a582a381938673a27382739143a372967163719731a6217621632198a032a0a94097402130321043a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a3715371437170313270
private theorem box27686_22_gram1834_checked : box27686_22_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1833_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1834_run (by decide +kernel)

private def box27686_22_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1833_right.bind (run row27686Orientation.signs 32 0x86b996b898b68673967176216321984097402130321084a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a37153714371973170313270))).map Grid.toRows)
private def box27686_22_gram1835_run0 : Option (Grid 12) := box27686_22_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1835_run0_eq : (box27686_22_gram1833_right.bind (run row27686Orientation.signs 32 0x86b996b898b68673967176216321984097402130321084a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a37153714371973170313270)) = box27686_22_gram1835_run0 := by decide +kernel

private def box27686_22_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1835_run0.bind (run row27686Orientation.signs 7 0x86b996b898b68673967176216321))).map Grid.toRows)
private def box27686_22_gram1835_run32 : Option (Grid 12) := box27686_22_gram1835_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1835_run32_eq : (box27686_22_gram1835_run0.bind (run row27686Orientation.signs 7 0x86b996b898b68673967176216321)) = box27686_22_gram1835_run32 := by decide +kernel

private theorem box27686_22_gram1835_run : box27686_22_gram1833_right.bind (run row27686Orientation.signs 39 0x86b996b898b68673967176216321984097402130321084a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a37153714371973170313270) = box27686_22_gram1835_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b68673967176216321984097402130321084a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a37153714371973170313270 box27686_22_gram1835_run0_eq (box27686_22_gram1835_run32_eq)

def box27686_22_gram1835 : Tree 12 := .close 39 0x86b996b898b68673967176216321984097402130321084a721a7617587a380a3a2738073a3724031762132a0213032a721a761a587a3a273a65376539143a0726352a37153714371973170313270
private theorem box27686_22_gram1835_checked : box27686_22_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1833_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1835_run (by decide +kernel)

def box27686_22_gram1833 : Tree 12 := .split 11 0x5273327070a26372a051503176a25371a27375a1a471 3 7 (83602503931771) box27686_22_gram1834 box27686_22_gram1835
private theorem box27686_22_gram1833_checked : box27686_22_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1832_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1833_run box27686_22_gram1833_left_eq box27686_22_gram1833_right_eq box27686_22_gram1834_checked box27686_22_gram1835_checked

private def box27686_22_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1832_right.bind (run row27686Orientation.signs 9 0x321021a7a2732130321032a721a7a273a371))).map Grid.toRows)
private def box27686_22_gram1836_run0 : Option (Grid 12) := box27686_22_gram1836_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1836_run0_eq : (box27686_22_gram1832_right.bind (run row27686Orientation.signs 9 0x321021a7a2732130321032a721a7a273a371)) = box27686_22_gram1836_run0 := by decide +kernel

private theorem box27686_22_gram1836_run : box27686_22_gram1832_right.bind (run row27686Orientation.signs 9 0x321021a7a2732130321032a721a7a273a371) = box27686_22_gram1836_run0 :=
  box27686_22_gram1836_run0_eq

def box27686_22_gram1836 : Tree 12 := .close 9 0x321021a7a2732130321032a721a7a273a371
private theorem box27686_22_gram1836_checked : box27686_22_gram1836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1832_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1836_run (by decide +kernel)

def box27686_22_gram1832 : Tree 12 := .split 7 0x2130327032a7507375a1a3717031 1 10 (150992513048507) box27686_22_gram1833 box27686_22_gram1836
private theorem box27686_22_gram1832_checked : box27686_22_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1826_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1832_run box27686_22_gram1832_left_eq box27686_22_gram1832_right_eq box27686_22_gram1833_checked box27686_22_gram1836_checked

def box27686_22_gram1826 : Tree 12 := .split 2 0x43a7a371 1 7 (-59722300216938) box27686_22_gram1827 box27686_22_gram1832
theorem box27686_22_gram1826_checked : box27686_22_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1812_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1826_run box27686_22_gram1826_left_eq box27686_22_gram1826_right_eq box27686_22_gram1827_checked box27686_22_gram1832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
