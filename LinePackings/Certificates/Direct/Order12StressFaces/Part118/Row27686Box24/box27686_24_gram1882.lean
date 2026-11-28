module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1881_left.bind (run row27686Orientation.signs 15 0x61a5a6537653635252732173637232a043a775a3a273a072a37153717031))).map Grid.toRows)
private def box27686_24_gram1882_run0 : Option (Grid 12) := box27686_24_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1882_run0_eq : (box27686_24_gram1881_left.bind (run row27686Orientation.signs 15 0x61a5a6537653635252732173637232a043a775a3a273a072a37153717031)) = box27686_24_gram1882_run0 := by decide +kernel

private theorem box27686_24_gram1882_run : box27686_24_gram1881_left.bind (run row27686Orientation.signs 15 0x61a5a6537653635252732173637232a043a775a3a273a072a37153717031) = box27686_24_gram1882_run0 :=
  box27686_24_gram1882_run0_eq

private def box27686_24_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1882_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1882_left : Option (Grid 12) := box27686_24_gram1882_leftRows.map Grid.ofRows
private theorem box27686_24_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1882_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1882_left := by decide +kernel

private def box27686_24_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1882_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1882_right : Option (Grid 12) := box27686_24_gram1882_rightRows.map Grid.ofRows
private theorem box27686_24_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1882_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1882_right := by decide +kernel

private def box27686_24_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1882_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173762132a0a940a273217353719731403132a0a273a0739143a0725471a37143717031))).map Grid.toRows)
private def box27686_24_gram1883_run0 : Option (Grid 12) := box27686_24_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1883_run0_eq : (box27686_24_gram1882_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173762132a0a940a273217353719731403132a0a273a0739143a0725471a37143717031)) = box27686_24_gram1883_run0 := by decide +kernel

private theorem box27686_24_gram1883_run : box27686_24_gram1882_left.bind (run row27686Orientation.signs 26 0x21735371762132a06175957475a3a2732173762132a0a940a273217353719731403132a0a273a0739143a0725471a37143717031) = box27686_24_gram1883_run0 :=
  box27686_24_gram1883_run0_eq

private def box27686_24_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1883_run0 0 0 1 10 (150619319047113) false).map Grid.toRows)
private def box27686_24_gram1883_left : Option (Grid 12) := box27686_24_gram1883_leftRows.map Grid.ofRows
private theorem box27686_24_gram1883_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1883_run0 0 0 1 10 (150619319047113) false = box27686_24_gram1883_left := by decide +kernel

private def box27686_24_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1883_run0 0 0 1 10 (150619319047113) true).map Grid.toRows)
private def box27686_24_gram1883_right : Option (Grid 12) := box27686_24_gram1883_rightRows.map Grid.ofRows
private theorem box27686_24_gram1883_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1883_run0 0 0 1 10 (150619319047113) true = box27686_24_gram1883_right := by decide +kernel

private def box27686_24_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1883_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1884_run0 : Option (Grid 12) := box27686_24_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1884_run0_eq : (box27686_24_gram1883_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1884_run0 := by decide +kernel

private theorem box27686_24_gram1884_run : box27686_24_gram1883_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1884_run0 :=
  box27686_24_gram1884_run0_eq

private def box27686_24_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1884_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1884_left : Option (Grid 12) := box27686_24_gram1884_leftRows.map Grid.ofRows
private theorem box27686_24_gram1884_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1884_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1884_left := by decide +kernel

private def box27686_24_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1884_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1884_right : Option (Grid 12) := box27686_24_gram1884_rightRows.map Grid.ofRows
private theorem box27686_24_gram1884_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1884_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1884_right := by decide +kernel

private def box27686_24_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1884_left.bind (run row27686Orientation.signs 32 0x61a5857382732173a621862132a0914061a575a390a3a27382738173217387a182a1a62132a0a940a273817321739143403132a087a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1885_run0 : Option (Grid 12) := box27686_24_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1885_run0_eq : (box27686_24_gram1884_left.bind (run row27686Orientation.signs 32 0x61a5857382732173a621862132a0914061a575a390a3a27382738173217387a182a1a62132a0a940a273817321739143403132a087a3a073a072a371537143717031)) = box27686_24_gram1885_run0 := by decide +kernel

private def box27686_24_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1885_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_24_gram1885_run32 : Option (Grid 12) := box27686_24_gram1885_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1885_run32_eq : (box27686_24_gram1885_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_24_gram1885_run32 := by decide +kernel

private theorem box27686_24_gram1885_run : box27686_24_gram1884_left.bind (run row27686Orientation.signs 33 0x61a5857382732173a621862132a0914061a575a390a3a27382738173217387a182a1a62132a0a940a273817321739143403132a087a3a073a072a371537143717031) = box27686_24_gram1885_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5857382732173a621862132a0914061a575a390a3a27382738173217387a182a1a62132a0a940a273817321739143403132a087a3a073a072a371537143717031 box27686_24_gram1885_run0_eq (box27686_24_gram1885_run32_eq)

private def box27686_24_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1885_run32 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1885_left : Option (Grid 12) := box27686_24_gram1885_leftRows.map Grid.ofRows
private theorem box27686_24_gram1885_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1885_run32 0 0 1 7 (-43633568092963) false = box27686_24_gram1885_left := by decide +kernel

private def box27686_24_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1885_run32 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1885_right : Option (Grid 12) := box27686_24_gram1885_rightRows.map Grid.ofRows
private theorem box27686_24_gram1885_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1885_run32 0 0 1 7 (-43633568092963) true = box27686_24_gram1885_right := by decide +kernel

private def box27686_24_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1885_left.bind (run row27686Orientation.signs 32 0x96b898b698a29671826197318621762192a0a94086b998b6617575a3a27381732173a0739853954391439043a0729671a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1886_run0 : Option (Grid 12) := box27686_24_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1886_run0_eq : (box27686_24_gram1885_left.bind (run row27686Orientation.signs 32 0x96b898b698a29671826197318621762192a0a94086b998b6617575a3a27381732173a0739853954391439043a0729671a4715471a37153714371973170317621)) = box27686_24_gram1886_run0 := by decide +kernel

private theorem box27686_24_gram1886_run : box27686_24_gram1885_left.bind (run row27686Orientation.signs 32 0x96b898b698a29671826197318621762192a0a94086b998b6617575a3a27381732173a0739853954391439043a0729671a4715471a37153714371973170317621) = box27686_24_gram1886_run0 :=
  box27686_24_gram1886_run0_eq

def box27686_24_gram1886 : Tree 12 := .close 32 0x96b898b698a29671826197318621762192a0a94086b998b6617575a3a27381732173a0739853954391439043a0729671a4715471a37153714371973170317621
private theorem box27686_24_gram1886_checked : box27686_24_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1885_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1886_run (by decide +kernel)

private def box27686_24_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1885_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69671637197318621762186b998b661758173217398539543914387a175a1967154715371437197317621))).map Grid.toRows)
private def box27686_24_gram1887_run0 : Option (Grid 12) := box27686_24_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1887_run0_eq : (box27686_24_gram1885_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69671637197318621762186b998b661758173217398539543914387a175a1967154715371437197317621)) = box27686_24_gram1887_run0 := by decide +kernel

private theorem box27686_24_gram1887_run : box27686_24_gram1885_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69671637197318621762186b998b661758173217398539543914387a175a1967154715371437197317621) = box27686_24_gram1887_run0 :=
  box27686_24_gram1887_run0_eq

def box27686_24_gram1887 : Tree 12 := .close 25 0x63b996b8b39898b69671637197318621762186b998b661758173217398539543914387a175a1967154715371437197317621
private theorem box27686_24_gram1887_checked : box27686_24_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1885_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1887_run (by decide +kernel)

def box27686_24_gram1885 : Tree 12 := .split 33 0x61a5857382732173a621862132a0914061a575a390a3a27382738173217387a182a1a62132a0a940a273817321739143403132a087a3a073a072a371537143717031 1 7 (-43633568092963) box27686_24_gram1886 box27686_24_gram1887
private theorem box27686_24_gram1885_checked : box27686_24_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1884_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1885_run box27686_24_gram1885_left_eq box27686_24_gram1885_right_eq box27686_24_gram1886_checked box27686_24_gram1887_checked

private def box27686_24_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1884_right.bind (run row27686Orientation.signs 32 0x8621914061a590a3857382738173217387a1a62132a0a940a27381732173a07387a182a1705132a0a2732173a07350737051403132a087a3a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1888_run0 : Option (Grid 12) := box27686_24_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1888_run0_eq : (box27686_24_gram1884_right.bind (run row27686Orientation.signs 32 0x8621914061a590a3857382738173217387a1a62132a0a940a27381732173a07387a182a1705132a0a2732173a07350737051403132a087a3a07350739143a072a371537143717031)) = box27686_24_gram1888_run0 := by decide +kernel

private def box27686_24_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1888_run0.bind (run row27686Orientation.signs 4 0x8621914061a590a3))).map Grid.toRows)
private def box27686_24_gram1888_run32 : Option (Grid 12) := box27686_24_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1888_run32_eq : (box27686_24_gram1888_run0.bind (run row27686Orientation.signs 4 0x8621914061a590a3)) = box27686_24_gram1888_run32 := by decide +kernel

private theorem box27686_24_gram1888_run : box27686_24_gram1884_right.bind (run row27686Orientation.signs 36 0x8621914061a590a3857382738173217387a1a62132a0a940a27381732173a07387a182a1705132a0a2732173a07350737051403132a087a3a07350739143a072a371537143717031) = box27686_24_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8621914061a590a3857382738173217387a1a62132a0a940a27381732173a07387a182a1705132a0a2732173a07350737051403132a087a3a07350739143a072a371537143717031 box27686_24_gram1888_run0_eq (box27686_24_gram1888_run32_eq)

private def box27686_24_gram1888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1888_run32 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1888_left : Option (Grid 12) := box27686_24_gram1888_leftRows.map Grid.ofRows
private theorem box27686_24_gram1888_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1888_run32 0 0 1 7 (-43633568092963) false = box27686_24_gram1888_left := by decide +kernel

private def box27686_24_gram1888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1888_run32 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1888_right : Option (Grid 12) := box27686_24_gram1888_rightRows.map Grid.ofRows
private theorem box27686_24_gram1888_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1888_run32 0 0 1 7 (-43633568092963) true = box27686_24_gram1888_right := by decide +kernel

private def box27686_24_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1888_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696716371973198a0a94086b998b6a07380739853954391439043a0729671a471547153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1889_run0 : Option (Grid 12) := box27686_24_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1889_run0_eq : (box27686_24_gram1888_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696716371973198a0a94086b998b6a07380739853954391439043a0729671a471547153714371973170317621)) = box27686_24_gram1889_run0 := by decide +kernel

private theorem box27686_24_gram1889_run : box27686_24_gram1888_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696716371973198a0a94086b998b6a07380739853954391439043a0729671a471547153714371973170317621) = box27686_24_gram1889_run0 :=
  box27686_24_gram1889_run0_eq

def box27686_24_gram1889 : Tree 12 := .close 26 0x63b996b8b39898b696716371973198a0a94086b998b6a07380739853954391439043a0729671a471547153714371973170317621
private theorem box27686_24_gram1889_checked : box27686_24_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1888_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1889_run (by decide +kernel)

private def box27686_24_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1888_right.bind (run row27686Orientation.signs 32 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1890_run0 : Option (Grid 12) := box27686_24_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1890_run0_eq : (box27686_24_gram1888_right.bind (run row27686Orientation.signs 32 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621)) = box27686_24_gram1890_run0 := by decide +kernel

private def box27686_24_gram1890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1890_run0.bind (run row27686Orientation.signs 14 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372))).map Grid.toRows)
private def box27686_24_gram1890_run32 : Option (Grid 12) := box27686_24_gram1890_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1890_run32_eq : (box27686_24_gram1890_run0.bind (run row27686Orientation.signs 14 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372)) = box27686_24_gram1890_run32 := by decide +kernel

private theorem box27686_24_gram1890_run : box27686_24_gram1888_right.bind (run row27686Orientation.signs 46 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621) = box27686_24_gram1890_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621 box27686_24_gram1890_run0_eq (box27686_24_gram1890_run32_eq)

def box27686_24_gram1890 : Tree 12 := .close 46 0x632132a063b996b8b39898b6617575a3a2732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621
private theorem box27686_24_gram1890_checked : box27686_24_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1888_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1890_run (by decide +kernel)

def box27686_24_gram1888 : Tree 12 := .split 36 0x8621914061a590a3857382738173217387a1a62132a0a940a27381732173a07387a182a1705132a0a2732173a07350737051403132a087a3a07350739143a072a371537143717031 1 7 (-43633568092963) box27686_24_gram1889 box27686_24_gram1890
private theorem box27686_24_gram1888_checked : box27686_24_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1884_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1888_run box27686_24_gram1888_left_eq box27686_24_gram1888_right_eq box27686_24_gram1889_checked box27686_24_gram1890_checked

def box27686_24_gram1884 : Tree 12 := .split 1 0x75a1 3 7 (48816410066278) box27686_24_gram1885 box27686_24_gram1888
private theorem box27686_24_gram1884_checked : box27686_24_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1883_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1884_run box27686_24_gram1884_left_eq box27686_24_gram1884_right_eq box27686_24_gram1885_checked box27686_24_gram1888_checked

private def box27686_24_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1883_right.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a390a380a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a390a3a2739753954387a154a180a1a471a371a031))).map Grid.toRows)
private def box27686_24_gram1891_run0 : Option (Grid 12) := box27686_24_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1891_run0_eq : (box27686_24_gram1883_right.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a390a380a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a390a3a2739753954387a154a180a1a471a371a031)) = box27686_24_gram1891_run0 := by decide +kernel

private def box27686_24_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1891_run0.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a3))).map Grid.toRows)
private def box27686_24_gram1891_run32 : Option (Grid 12) := box27686_24_gram1891_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1891_run32_eq : (box27686_24_gram1891_run0.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a3)) = box27686_24_gram1891_run32 := by decide +kernel

private def box27686_24_gram1891_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1891_run32.bind (run row27686Orientation.signs 20 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371))).map Grid.toRows)
private def box27686_24_gram1891_run64 : Option (Grid 12) := box27686_24_gram1891_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1891_run64_eq : (box27686_24_gram1891_run32.bind (run row27686Orientation.signs 20 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371)) = box27686_24_gram1891_run64 := by decide +kernel

private theorem box27686_24_gram1891_run : box27686_24_gram1883_right.bind (run row27686Orientation.signs 84 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a390a380a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a390a3a2739753954387a154a180a1a471a371a031) = box27686_24_gram1891_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a390a380a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a390a3a2739753954387a154a180a1a471a371a031 box27686_24_gram1891_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a3 box27686_24_gram1891_run32_eq (box27686_24_gram1891_run64_eq))

def box27686_24_gram1891 : Tree 12 := .close 84 0xb3a6ba86637575a3a653a382a632763282618621632186b963b996b8b39898b661a596a381a25371a6218621632132a0a940984086b963b921a798b661a5b38496a390a3b493a2738273217381a2a6218621632132a0a940984063b984a781a721a76175b38475a390a380a3a2738273217387a1967153719731a0314031762132a0a940914084a743a781a721a7617587a375a390a3a2739753954387a154a180a1a471a371a031
private theorem box27686_24_gram1891_checked : box27686_24_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1883_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1891_run (by decide +kernel)

def box27686_24_gram1883 : Tree 12 := .split 26 0x21735371762132a06175957475a3a2732173762132a0a940a273217353719731403132a0a273a0739143a0725471a37143717031 1 10 (150619319047113) box27686_24_gram1884 box27686_24_gram1891
private theorem box27686_24_gram1883_checked : box27686_24_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1882_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1883_run box27686_24_gram1883_left_eq box27686_24_gram1883_right_eq box27686_24_gram1884_checked box27686_24_gram1891_checked

private def box27686_24_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1882_right.bind (run row27686Orientation.signs 32 0x537142a721a79574a174a2738273762132a05073914364a19671a47164719731a0314031a6212130321043a76175a17487a375a3a27321739143a0725471a37153714371703176212130))).map Grid.toRows)
private def box27686_24_gram1892_run0 : Option (Grid 12) := box27686_24_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1892_run0_eq : (box27686_24_gram1882_right.bind (run row27686Orientation.signs 32 0x537142a721a79574a174a2738273762132a05073914364a19671a47164719731a0314031a6212130321043a76175a17487a375a3a27321739143a0725471a37153714371703176212130)) = box27686_24_gram1892_run0 := by decide +kernel

private def box27686_24_gram1892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1892_run0.bind (run row27686Orientation.signs 5 0x537142a721a79574a174))).map Grid.toRows)
private def box27686_24_gram1892_run32 : Option (Grid 12) := box27686_24_gram1892_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1892_run32_eq : (box27686_24_gram1892_run0.bind (run row27686Orientation.signs 5 0x537142a721a79574a174)) = box27686_24_gram1892_run32 := by decide +kernel

private theorem box27686_24_gram1892_run : box27686_24_gram1882_right.bind (run row27686Orientation.signs 37 0x537142a721a79574a174a2738273762132a05073914364a19671a47164719731a0314031a6212130321043a76175a17487a375a3a27321739143a0725471a37153714371703176212130) = box27686_24_gram1892_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x537142a721a79574a174a2738273762132a05073914364a19671a47164719731a0314031a6212130321043a76175a17487a375a3a27321739143a0725471a37153714371703176212130 box27686_24_gram1892_run0_eq (box27686_24_gram1892_run32_eq)

private def box27686_24_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1892_run32 0 0 1 10 (147396513676141) false).map Grid.toRows)
private def box27686_24_gram1892_left : Option (Grid 12) := box27686_24_gram1892_leftRows.map Grid.ofRows
private theorem box27686_24_gram1892_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1892_run32 0 0 1 10 (147396513676141) false = box27686_24_gram1892_left := by decide +kernel

private def box27686_24_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1892_run32 0 0 1 10 (147396513676141) true).map Grid.toRows)
private def box27686_24_gram1892_right : Option (Grid 12) := box27686_24_gram1892_rightRows.map Grid.ofRows
private theorem box27686_24_gram1892_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1892_run32 0 0 1 10 (147396513676141) true = box27686_24_gram1892_right := by decide +kernel

private def box27686_24_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1892_left.bind (run row27686Orientation.signs 32 0x95749753b16287a182a1b781762132a06490a9409640954064756175b79490a3b193a273817397536052a05150317621a9402130b384957490a352735371534132a0a94084a79753954387a175a154a1a471a031))).map Grid.toRows)
private def box27686_24_gram1893_run0 : Option (Grid 12) := box27686_24_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1893_run0_eq : (box27686_24_gram1892_left.bind (run row27686Orientation.signs 32 0x95749753b16287a182a1b781762132a06490a9409640954064756175b79490a3b193a273817397536052a05150317621a9402130b384957490a352735371534132a0a94084a79753954387a175a154a1a471a031)) = box27686_24_gram1893_run0 := by decide +kernel

private def box27686_24_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1893_run0.bind (run row27686Orientation.signs 10 0x95749753b16287a182a1b781762132a06490a940))).map Grid.toRows)
private def box27686_24_gram1893_run32 : Option (Grid 12) := box27686_24_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1893_run32_eq : (box27686_24_gram1893_run0.bind (run row27686Orientation.signs 10 0x95749753b16287a182a1b781762132a06490a940)) = box27686_24_gram1893_run32 := by decide +kernel

private theorem box27686_24_gram1893_run : box27686_24_gram1892_left.bind (run row27686Orientation.signs 42 0x95749753b16287a182a1b781762132a06490a9409640954064756175b79490a3b193a273817397536052a05150317621a9402130b384957490a352735371534132a0a94084a79753954387a175a154a1a471a031) = box27686_24_gram1893_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x95749753b16287a182a1b781762132a06490a9409640954064756175b79490a3b193a273817397536052a05150317621a9402130b384957490a352735371534132a0a94084a79753954387a175a154a1a471a031 box27686_24_gram1893_run0_eq (box27686_24_gram1893_run32_eq)

private def box27686_24_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1893_run32 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1893_left : Option (Grid 12) := box27686_24_gram1893_leftRows.map Grid.ofRows
private theorem box27686_24_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1893_run32 0 0 3 7 (48816410066278) false = box27686_24_gram1893_left := by decide +kernel

private def box27686_24_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1893_run32 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1893_right : Option (Grid 12) := box27686_24_gram1893_rightRows.map Grid.ofRows
private theorem box27686_24_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1893_run32 0 0 3 7 (48816410066278) true = box27686_24_gram1893_right := by decide +kernel

private def box27686_24_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1893_left.bind (run row27686Orientation.signs 26 0xb265b593b28382735273954382a1b571b371537132a043a7b176b1756175b794957487a375a321739753a072b571a37153717031))).map Grid.toRows)
private def box27686_24_gram1894_run0 : Option (Grid 12) := box27686_24_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1894_run0_eq : (box27686_24_gram1893_left.bind (run row27686Orientation.signs 26 0xb265b593b28382735273954382a1b571b371537132a043a7b176b1756175b794957487a375a321739753a072b571a37153717031)) = box27686_24_gram1894_run0 := by decide +kernel

private theorem box27686_24_gram1894_run : box27686_24_gram1893_left.bind (run row27686Orientation.signs 26 0xb265b593b28382735273954382a1b571b371537132a043a7b176b1756175b794957487a375a321739753a072b571a37153717031) = box27686_24_gram1894_run0 :=
  box27686_24_gram1894_run0_eq

def box27686_24_gram1894 : Tree 12 := .close 26 0xb265b593b28382735273954382a1b571b371537132a043a7b176b1756175b794957487a375a321739753a072b571a37153717031
private theorem box27686_24_gram1894_checked : box27686_24_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1893_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1894_run (by decide +kernel)

private def box27686_24_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1893_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176617587a375a3b193914398a2a37282a1b781537153418621762192a032a0a940964043a721a76475b1756175b38487a375a390a3b193a2738273817321739143a372a072b781b571a37143717031))).map Grid.toRows)
private def box27686_24_gram1895_run0 : Option (Grid 12) := box27686_24_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1895_run0_eq : (box27686_24_gram1893_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176617587a375a3b193914398a2a37282a1b781537153418621762192a032a0a940964043a721a76475b1756175b38487a375a390a3b193a2738273817321739143a372a072b781b571a37143717031)) = box27686_24_gram1895_run0 := by decide +kernel

private def box27686_24_gram1895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1895_run0.bind (run row27686Orientation.signs 13 0x816286b186b981a798b6b176617587a375a3b193914398a2a372))).map Grid.toRows)
private def box27686_24_gram1895_run32 : Option (Grid 12) := box27686_24_gram1895_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1895_run32_eq : (box27686_24_gram1895_run0.bind (run row27686Orientation.signs 13 0x816286b186b981a798b6b176617587a375a3b193914398a2a372)) = box27686_24_gram1895_run32 := by decide +kernel

private theorem box27686_24_gram1895_run : box27686_24_gram1893_right.bind (run row27686Orientation.signs 45 0x816286b186b981a798b6b176617587a375a3b193914398a2a37282a1b781537153418621762192a032a0a940964043a721a76475b1756175b38487a375a390a3b193a2738273817321739143a372a072b781b571a37143717031) = box27686_24_gram1895_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x816286b186b981a798b6b176617587a375a3b193914398a2a37282a1b781537153418621762192a032a0a940964043a721a76475b1756175b38487a375a390a3b193a2738273817321739143a372a072b781b571a37143717031 box27686_24_gram1895_run0_eq (box27686_24_gram1895_run32_eq)

def box27686_24_gram1895 : Tree 12 := .close 45 0x816286b186b981a798b6b176617587a375a3b193914398a2a37282a1b781537153418621762192a032a0a940964043a721a76475b1756175b38487a375a390a3b193a2738273817321739143a372a072b781b571a37143717031
private theorem box27686_24_gram1895_checked : box27686_24_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1893_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1895_run (by decide +kernel)

def box27686_24_gram1893 : Tree 12 := .split 42 0x95749753b16287a182a1b781762132a06490a9409640954064756175b79490a3b193a273817397536052a05150317621a9402130b384957490a352735371534132a0a94084a79753954387a175a154a1a471a031 3 7 (48816410066278) box27686_24_gram1894 box27686_24_gram1895
private theorem box27686_24_gram1893_checked : box27686_24_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1892_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1893_run box27686_24_gram1893_left_eq box27686_24_gram1893_right_eq box27686_24_gram1894_checked box27686_24_gram1895_checked

private def box27686_24_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1892_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b1939143b162a63286217621632132a0a9402130321063b943a781a721a796756175b384957487a375a3b783a2739753954384a287a154a182a142a1a471a371a031))).map Grid.toRows)
private def box27686_24_gram1896_run0 : Option (Grid 12) := box27686_24_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1896_run0_eq : (box27686_24_gram1892_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b79497a3b1939143b162a63286217621632132a0a9402130321063b943a781a721a796756175b384957487a375a3b783a2739753954384a287a154a182a142a1a471a371a031)) = box27686_24_gram1896_run0 := by decide +kernel

private def box27686_24_gram1896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1896_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a5b79497a3b193))).map Grid.toRows)
private def box27686_24_gram1896_run32 : Option (Grid 12) := box27686_24_gram1896_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1896_run32_eq : (box27686_24_gram1896_run0.bind (run row27686Orientation.signs 6 0x81b6b17661a5b79497a3b193)) = box27686_24_gram1896_run32 := by decide +kernel

private theorem box27686_24_gram1896_run : box27686_24_gram1892_right.bind (run row27686Orientation.signs 38 0x81b6b17661a5b79497a3b1939143b162a63286217621632132a0a9402130321063b943a781a721a796756175b384957487a375a3b783a2739753954384a287a154a182a142a1a471a371a031) = box27686_24_gram1896_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81b6b17661a5b79497a3b1939143b162a63286217621632132a0a9402130321063b943a781a721a796756175b384957487a375a3b783a2739753954384a287a154a182a142a1a471a371a031 box27686_24_gram1896_run0_eq (box27686_24_gram1896_run32_eq)

def box27686_24_gram1896 : Tree 12 := .close 38 0x81b6b17661a5b79497a3b1939143b162a63286217621632132a0a9402130321063b943a781a721a796756175b384957487a375a3b783a2739753954384a287a154a182a142a1a471a371a031
private theorem box27686_24_gram1896_checked : box27686_24_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1892_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1896_run (by decide +kernel)

def box27686_24_gram1892 : Tree 12 := .split 37 0x537142a721a79574a174a2738273762132a05073914364a19671a47164719731a0314031a6212130321043a76175a17487a375a3a27321739143a0725471a37153714371703176212130 1 10 (147396513676141) box27686_24_gram1893 box27686_24_gram1896
private theorem box27686_24_gram1892_checked : box27686_24_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1882_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1892_run box27686_24_gram1892_left_eq box27686_24_gram1892_right_eq box27686_24_gram1893_checked box27686_24_gram1896_checked

def box27686_24_gram1882 : Tree 12 := .split 15 0x61a5a6537653635252732173637232a043a775a3a273a072a37153717031 1 7 (-37951765890128) box27686_24_gram1883 box27686_24_gram1892
theorem box27686_24_gram1882_checked : box27686_24_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1881_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1882_run box27686_24_gram1882_left_eq box27686_24_gram1882_right_eq box27686_24_gram1883_checked box27686_24_gram1892_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
