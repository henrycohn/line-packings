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
private theorem box27686_29_gram2793_run : box27686_29_gram2777_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2777_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2777_right

private def box27686_29_gram2793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2777_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2793_left : Option (Grid 12) := box27686_29_gram2793_leftRows.map Grid.ofRows
private theorem box27686_29_gram2793_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2777_right 0 0 1 7 (-62419363790849) false = box27686_29_gram2793_left := by decide +kernel

private def box27686_29_gram2793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2777_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2793_right : Option (Grid 12) := box27686_29_gram2793_rightRows.map Grid.ofRows
private theorem box27686_29_gram2793_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2777_right 0 0 1 7 (-62419363790849) true = box27686_29_gram2793_right := by decide +kernel

private def box27686_29_gram2794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2793_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031))).map Grid.toRows)
private def box27686_29_gram2794_run0 : Option (Grid 12) := box27686_29_gram2794_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2794_run0_eq : (box27686_29_gram2793_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031)) = box27686_29_gram2794_run0 := by decide +kernel

private theorem box27686_29_gram2794_run : box27686_29_gram2793_left.bind (run row27686Orientation.signs 5 0x507375a1a47132717031) = box27686_29_gram2794_run0 :=
  box27686_29_gram2794_run0_eq

private def box27686_29_gram2794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2794_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2794_left : Option (Grid 12) := box27686_29_gram2794_leftRows.map Grid.ofRows
private theorem box27686_29_gram2794_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2794_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2794_left := by decide +kernel

private def box27686_29_gram2794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2794_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2794_right : Option (Grid 12) := box27686_29_gram2794_rightRows.map Grid.ofRows
private theorem box27686_29_gram2794_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2794_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2794_right := by decide +kernel

private def box27686_29_gram2795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2794_left.bind (run row27686Orientation.signs 18 0x637276538193984021738073914350314031327084a743a787a36372a371537170313270))).map Grid.toRows)
private def box27686_29_gram2795_run0 : Option (Grid 12) := box27686_29_gram2795_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2795_run0_eq : (box27686_29_gram2794_left.bind (run row27686Orientation.signs 18 0x637276538193984021738073914350314031327084a743a787a36372a371537170313270)) = box27686_29_gram2795_run0 := by decide +kernel

private theorem box27686_29_gram2795_run : box27686_29_gram2794_left.bind (run row27686Orientation.signs 18 0x637276538193984021738073914350314031327084a743a787a36372a371537170313270) = box27686_29_gram2795_run0 :=
  box27686_29_gram2795_run0_eq

private def box27686_29_gram2795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2795_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2795_left : Option (Grid 12) := box27686_29_gram2795_leftRows.map Grid.ofRows
private theorem box27686_29_gram2795_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2795_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2795_left := by decide +kernel

private def box27686_29_gram2795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2795_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2795_right : Option (Grid 12) := box27686_29_gram2795_rightRows.map Grid.ofRows
private theorem box27686_29_gram2795_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2795_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2795_right := by decide +kernel

private def box27686_29_gram2796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2795_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537121a043a79783a27382735273807387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2796_run0 : Option (Grid 12) := box27686_29_gram2796_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2796_run0_eq : (box27686_29_gram2795_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537121a043a79783a27382735273807387a175a182a1a471a371a051)) = box27686_29_gram2796_run0 := by decide +kernel

private def box27686_29_gram2796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2796_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_29_gram2796_run32 : Option (Grid 12) := box27686_29_gram2796_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2796_run32_eq : (box27686_29_gram2796_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_29_gram2796_run32 := by decide +kernel

private theorem box27686_29_gram2796_run : box27686_29_gram2795_left.bind (run row27686Orientation.signs 34 0x826186b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537121a043a79783a27382735273807387a175a182a1a471a371a051) = box27686_29_gram2796_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537121a043a79783a27382735273807387a175a182a1a471a371a051 box27686_29_gram2796_run0_eq (box27686_29_gram2796_run32_eq)

def box27686_29_gram2796 : Tree 12 := .close 34 0x826186b996b89675617597838273984387a195718621762184a0974061a58193a653765391436352537121a043a79783a27382735273807387a175a182a1a471a371a051
private theorem box27686_29_gram2796_checked : box27686_29_gram2796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2795_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2796_run (by decide +kernel)

private def box27686_29_gram2797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2795_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762161a584938193a653765391436352537184a743a7527387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2797_run0 : Option (Grid 12) := box27686_29_gram2797_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2797_run0_eq : (box27686_29_gram2795_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762161a584938193a653765391436352537184a743a7527387a175a1a471a371)) = box27686_29_gram2797_run0 := by decide +kernel

private def box27686_29_gram2797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2797_run0.bind (run row27686Orientation.signs 3 0x98b696759843))).map Grid.toRows)
private def box27686_29_gram2797_run32 : Option (Grid 12) := box27686_29_gram2797_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2797_run32_eq : (box27686_29_gram2797_run0.bind (run row27686Orientation.signs 3 0x98b696759843)) = box27686_29_gram2797_run32 := by decide +kernel

private theorem box27686_29_gram2797_run : box27686_29_gram2795_right.bind (run row27686Orientation.signs 35 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762161a584938193a653765391436352537184a743a7527387a175a1a471a371) = box27686_29_gram2797_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762161a584938193a653765391436352537184a743a7527387a175a1a471a371 box27686_29_gram2797_run0_eq (box27686_29_gram2797_run32_eq)

def box27686_29_gram2797 : Tree 12 := .close 35 0x98b6967598438621762184a021a086b996756175a27382738073984387a19571a05197415031762161a584938193a653765391436352537184a743a7527387a175a1a471a371
private theorem box27686_29_gram2797_checked : box27686_29_gram2797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2795_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2797_run (by decide +kernel)

def box27686_29_gram2795 : Tree 12 := .split 18 0x637276538193984021738073914350314031327084a743a787a36372a371537170313270 1 10 (136203488554297) box27686_29_gram2796 box27686_29_gram2797
private theorem box27686_29_gram2795_checked : box27686_29_gram2795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2794_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2795_run box27686_29_gram2795_left_eq box27686_29_gram2795_right_eq box27686_29_gram2796_checked box27686_29_gram2797_checked

private def box27686_29_gram2798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2794_right.bind (run row27686Orientation.signs 27 0x849381936352984097405273807391436372503140313270213084a743a787a376536372a37163715371327170519731753170313270))).map Grid.toRows)
private def box27686_29_gram2798_run0 : Option (Grid 12) := box27686_29_gram2798_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2798_run0_eq : (box27686_29_gram2794_right.bind (run row27686Orientation.signs 27 0x849381936352984097405273807391436372503140313270213084a743a787a376536372a37163715371327170519731753170313270)) = box27686_29_gram2798_run0 := by decide +kernel

private theorem box27686_29_gram2798_run : box27686_29_gram2794_right.bind (run row27686Orientation.signs 27 0x849381936352984097405273807391436372503140313270213084a743a787a376536372a37163715371327170519731753170313270) = box27686_29_gram2798_run0 :=
  box27686_29_gram2798_run0_eq

private def box27686_29_gram2798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2798_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2798_left : Option (Grid 12) := box27686_29_gram2798_leftRows.map Grid.ofRows
private theorem box27686_29_gram2798_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2798_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2798_left := by decide +kernel

private def box27686_29_gram2798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2798_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2798_right : Option (Grid 12) := box27686_29_gram2798_rightRows.map Grid.ofRows
private theorem box27686_29_gram2798_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2798_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2798_right := by decide +kernel

private def box27686_29_gram2799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2798_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598438621762184a082a0974086b99675617596a381938073984395439143904363526152763287a1957153717051543184a021a0a94043a7a67587a3a2735273765375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2799_run0 : Option (Grid 12) := box27686_29_gram2799_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2799_run0_eq : (box27686_29_gram2798_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598438621762184a082a0974086b99675617596a381938073984395439143904363526152763287a1957153717051543184a021a0a94043a7a67587a3a2735273765375a154a182a1a471a371a051)) = box27686_29_gram2799_run0 := by decide +kernel

private def box27686_29_gram2799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2799_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675637598438621762184a082a0974086b9))).map Grid.toRows)
private def box27686_29_gram2799_run32 : Option (Grid 12) := box27686_29_gram2799_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2799_run32_eq : (box27686_29_gram2799_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69675637598438621762184a082a0974086b9)) = box27686_29_gram2799_run32 := by decide +kernel

private theorem box27686_29_gram2799_run : box27686_29_gram2798_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b69675637598438621762184a082a0974086b99675617596a381938073984395439143904363526152763287a1957153717051543184a021a0a94043a7a67587a3a2735273765375a154a182a1a471a371a051) = box27686_29_gram2799_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b69675637598438621762184a082a0974086b99675617596a381938073984395439143904363526152763287a1957153717051543184a021a0a94043a7a67587a3a2735273765375a154a182a1a471a371a051 box27686_29_gram2799_run0_eq (box27686_29_gram2799_run32_eq)

def box27686_29_gram2799 : Tree 12 := .close 45 0x63b996b8b39898b69675637598438621762184a082a0974086b99675617596a381938073984395439143904363526152763287a1957153717051543184a021a0a94043a7a67587a3a2735273765375a154a182a1a471a371a051
private theorem box27686_29_gram2799_checked : box27686_29_gram2799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2798_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2799_run (by decide +kernel)

private def box27686_29_gram2800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2798_right.bind (run row27686Orientation.signs 32 0x98b696759843957197418621762184a082a09740213086b9967561758193a27398439543914390439571a0515031762184a03270974061a580737051534154314031a621213043a732a761a587a3a273a073a653765375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2800_run0 : Option (Grid 12) := box27686_29_gram2800_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2800_run0_eq : (box27686_29_gram2798_right.bind (run row27686Orientation.signs 32 0x98b696759843957197418621762184a082a09740213086b9967561758193a27398439543914390439571a0515031762184a03270974061a580737051534154314031a621213043a732a761a587a3a273a073a653765375a154a182a1a471a371a051)) = box27686_29_gram2800_run0 := by decide +kernel

private def box27686_29_gram2800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2800_run0.bind (run row27686Orientation.signs 17 0x98b696759843957197418621762184a082a09740213086b9967561758193a2739843))).map Grid.toRows)
private def box27686_29_gram2800_run32 : Option (Grid 12) := box27686_29_gram2800_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2800_run32_eq : (box27686_29_gram2800_run0.bind (run row27686Orientation.signs 17 0x98b696759843957197418621762184a082a09740213086b9967561758193a2739843)) = box27686_29_gram2800_run32 := by decide +kernel

private theorem box27686_29_gram2800_run : box27686_29_gram2798_right.bind (run row27686Orientation.signs 49 0x98b696759843957197418621762184a082a09740213086b9967561758193a27398439543914390439571a0515031762184a03270974061a580737051534154314031a621213043a732a761a587a3a273a073a653765375a154a182a1a471a371a051) = box27686_29_gram2800_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b696759843957197418621762184a082a09740213086b9967561758193a27398439543914390439571a0515031762184a03270974061a580737051534154314031a621213043a732a761a587a3a273a073a653765375a154a182a1a471a371a051 box27686_29_gram2800_run0_eq (box27686_29_gram2800_run32_eq)

def box27686_29_gram2800 : Tree 12 := .close 49 0x98b696759843957197418621762184a082a09740213086b9967561758193a27398439543914390439571a0515031762184a03270974061a580737051534154314031a621213043a732a761a587a3a273a073a653765375a154a182a1a471a371a051
private theorem box27686_29_gram2800_checked : box27686_29_gram2800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2798_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2800_run (by decide +kernel)

def box27686_29_gram2798 : Tree 12 := .split 27 0x849381936352984097405273807391436372503140313270213084a743a787a376536372a37163715371327170519731753170313270 1 10 (136203488554297) box27686_29_gram2799 box27686_29_gram2800
private theorem box27686_29_gram2798_checked : box27686_29_gram2798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2794_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2798_run box27686_29_gram2798_left_eq box27686_29_gram2798_right_eq box27686_29_gram2799_checked box27686_29_gram2800_checked

def box27686_29_gram2794 : Tree 12 := .split 5 0x507375a1a47132717031 3 7 (85988642750899) box27686_29_gram2795 box27686_29_gram2798
private theorem box27686_29_gram2794_checked : box27686_29_gram2794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2793_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2794_run box27686_29_gram2794_left_eq box27686_29_gram2794_right_eq box27686_29_gram2795_checked box27686_29_gram2798_checked

private def box27686_29_gram2801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2793_right.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_29_gram2801_run0 : Option (Grid 12) := box27686_29_gram2801_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2801_run0_eq : (box27686_29_gram2793_right.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_29_gram2801_run0 := by decide +kernel

private theorem box27686_29_gram2801_run : box27686_29_gram2793_right.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_29_gram2801_run0 :=
  box27686_29_gram2801_run0_eq

private def box27686_29_gram2801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2801_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2801_left : Option (Grid 12) := box27686_29_gram2801_leftRows.map Grid.ofRows
private theorem box27686_29_gram2801_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2801_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2801_left := by decide +kernel

private def box27686_29_gram2801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2801_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2801_right : Option (Grid 12) := box27686_29_gram2801_rightRows.map Grid.ofRows
private theorem box27686_29_gram2801_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2801_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2801_right := by decide +kernel

private def box27686_29_gram2802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2801_left.bind (run row27686Orientation.signs 20 0x819363529840527321738073914363724031327084a743a732a787a376536372a371537170313270))).map Grid.toRows)
private def box27686_29_gram2802_run0 : Option (Grid 12) := box27686_29_gram2802_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2802_run0_eq : (box27686_29_gram2801_left.bind (run row27686Orientation.signs 20 0x819363529840527321738073914363724031327084a743a732a787a376536372a371537170313270)) = box27686_29_gram2802_run0 := by decide +kernel

private theorem box27686_29_gram2802_run : box27686_29_gram2801_left.bind (run row27686Orientation.signs 20 0x819363529840527321738073914363724031327084a743a732a787a376536372a371537170313270) = box27686_29_gram2802_run0 :=
  box27686_29_gram2802_run0_eq

private def box27686_29_gram2802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2802_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2802_left : Option (Grid 12) := box27686_29_gram2802_leftRows.map Grid.ofRows
private theorem box27686_29_gram2802_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2802_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2802_left := by decide +kernel

private def box27686_29_gram2802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2802_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2802_right : Option (Grid 12) := box27686_29_gram2802_rightRows.map Grid.ofRows
private theorem box27686_29_gram2802_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2802_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2802_right := by decide +kernel

private def box27686_29_gram2803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2802_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b8967561759571973186217621984061a58493819382738073914390438471a621984084a743a761a587a3a273a653765387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2803_run0 : Option (Grid 12) := box27686_29_gram2803_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2803_run0_eq : (box27686_29_gram2802_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b8967561759571973186217621984061a58493819382738073914390438471a621984084a743a761a587a3a273a653765387a175a182a1a471a371)) = box27686_29_gram2803_run0 := by decide +kernel

private def box27686_29_gram2803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2803_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621))).map Grid.toRows)
private def box27686_29_gram2803_run32 : Option (Grid 12) := box27686_29_gram2803_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2803_run32_eq : (box27686_29_gram2803_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621)) = box27686_29_gram2803_run32 := by decide +kernel

private theorem box27686_29_gram2803_run : box27686_29_gram2802_left.bind (run row27686Orientation.signs 36 0x96b898b696718621762186b996b8967561759571973186217621984061a58493819382738073914390438471a621984084a743a761a587a3a273a653765387a175a182a1a471a371) = box27686_29_gram2803_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696718621762186b996b8967561759571973186217621984061a58493819382738073914390438471a621984084a743a761a587a3a273a653765387a175a182a1a471a371 box27686_29_gram2803_run0_eq (box27686_29_gram2803_run32_eq)

def box27686_29_gram2803 : Tree 12 := .close 36 0x96b898b696718621762186b996b8967561759571973186217621984061a58493819382738073914390438471a621984084a743a761a587a3a273a653765387a175a182a1a471a371
private theorem box27686_29_gram2803_checked : box27686_29_gram2803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2802_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2803_run (by decide +kernel)

private def box27686_29_gram2804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2802_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186217621984086b996756175957184719731762161a5819382739143a6219840213084a743a732a761a587a3a273a65387a175a1a371))).map Grid.toRows)
private def box27686_29_gram2804_run0 : Option (Grid 12) := box27686_29_gram2804_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2804_run0_eq : (box27686_29_gram2802_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186217621984086b996756175957184719731762161a5819382739143a6219840213084a743a732a761a587a3a273a65387a175a1a371)) = box27686_29_gram2804_run0 := by decide +kernel

private theorem box27686_29_gram2804_run : box27686_29_gram2802_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186217621984086b996756175957184719731762161a5819382739143a6219840213084a743a732a761a587a3a273a65387a175a1a371) = box27686_29_gram2804_run0 :=
  box27686_29_gram2804_run0_eq

def box27686_29_gram2804 : Tree 12 := .close 31 0x86b996b898b6967186217621984086b996756175957184719731762161a5819382739143a6219840213084a743a732a761a587a3a273a65387a175a1a371
private theorem box27686_29_gram2804_checked : box27686_29_gram2804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2802_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2804_run (by decide +kernel)

def box27686_29_gram2802 : Tree 12 := .split 20 0x819363529840527321738073914363724031327084a743a732a787a376536372a371537170313270 1 10 (136203488554297) box27686_29_gram2803 box27686_29_gram2804
private theorem box27686_29_gram2802_checked : box27686_29_gram2802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2801_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2802_run box27686_29_gram2802_left_eq box27686_29_gram2802_right_eq box27686_29_gram2803_checked box27686_29_gram2804_checked

private def box27686_29_gram2805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2801_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b96175967176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270))).map Grid.toRows)
private def box27686_29_gram2805_run0 : Option (Grid 12) := box27686_29_gram2805_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2805_run0_eq : (box27686_29_gram2801_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b96175967176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270)) = box27686_29_gram2805_run0 := by decide +kernel

private def box27686_29_gram2805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2805_run0.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b961759671762161757621))).map Grid.toRows)
private def box27686_29_gram2805_run32 : Option (Grid 12) := box27686_29_gram2805_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2805_run32_eq : (box27686_29_gram2805_run0.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b961759671762161757621)) = box27686_29_gram2805_run32 := by decide +kernel

private theorem box27686_29_gram2805_run : box27686_29_gram2801_right.bind (run row27686Orientation.signs 63 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b96175967176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270) = box27686_29_gram2805_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b96175967176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270 box27686_29_gram2805_run0_eq (box27686_29_gram2805_run32_eq)

def box27686_29_gram2805 : Tree 12 := .close 63 0x81628132826186b996b898b69671862186b996b898b661a5a671967182618621762186b998b661a5a671967182618621762186b96175967176216175762161a58193a621984061a5a65376536352973184a097402130a273827352738073914363724031327084a743a732a787a3a07376536372a072a371537170313270
private theorem box27686_29_gram2805_checked : box27686_29_gram2805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2801_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2805_run (by decide +kernel)

def box27686_29_gram2801 : Tree 12 := .split 3 0x75a1a4717031 3 7 (85988642750899) box27686_29_gram2802 box27686_29_gram2805
private theorem box27686_29_gram2801_checked : box27686_29_gram2801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2793_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2801_run box27686_29_gram2801_left_eq box27686_29_gram2801_right_eq box27686_29_gram2802_checked box27686_29_gram2805_checked

def box27686_29_gram2793 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2794 box27686_29_gram2801
theorem box27686_29_gram2793_checked : box27686_29_gram2793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2777_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2793_run box27686_29_gram2793_left_eq box27686_29_gram2793_right_eq box27686_29_gram2794_checked box27686_29_gram2801_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
