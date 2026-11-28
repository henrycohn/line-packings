module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1816_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram1832_run0 : Option (Grid 12) := box27686_23_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1832_run0_eq : (box27686_23_gram1816_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1832_run0 := by decide +kernel

private theorem box27686_23_gram1832_run : box27686_23_gram1816_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1832_run0 :=
  box27686_23_gram1832_run0_eq

private def box27686_23_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1832_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1832_left : Option (Grid 12) := box27686_23_gram1832_leftRows.map Grid.ofRows
private theorem box27686_23_gram1832_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1832_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1832_left := by decide +kernel

private def box27686_23_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1832_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1832_right : Option (Grid 12) := box27686_23_gram1832_rightRows.map Grid.ofRows
private theorem box27686_23_gram1832_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1832_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1832_right := by decide +kernel

private def box27686_23_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1832_left.bind (run row27686Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27686_23_gram1833_run0 : Option (Grid 12) := box27686_23_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1833_run0_eq : (box27686_23_gram1832_left.bind (run row27686Orientation.signs 1 0x9753)) = box27686_23_gram1833_run0 := by decide +kernel

private theorem box27686_23_gram1833_run : box27686_23_gram1832_left.bind (run row27686Orientation.signs 1 0x9753) = box27686_23_gram1833_run0 :=
  box27686_23_gram1833_run0_eq

private def box27686_23_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1833_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1833_left : Option (Grid 12) := box27686_23_gram1833_leftRows.map Grid.ofRows
private theorem box27686_23_gram1833_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1833_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1833_left := by decide +kernel

private def box27686_23_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1833_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1833_right : Option (Grid 12) := box27686_23_gram1833_rightRows.map Grid.ofRows
private theorem box27686_23_gram1833_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1833_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1833_right := by decide +kernel

private def box27686_23_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1833_left.bind (run row27686Orientation.signs 13 0x63723270a375537170514031507375a163714371327175317031))).map Grid.toRows)
private def box27686_23_gram1834_run0 : Option (Grid 12) := box27686_23_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1834_run0_eq : (box27686_23_gram1833_left.bind (run row27686Orientation.signs 13 0x63723270a375537170514031507375a163714371327175317031)) = box27686_23_gram1834_run0 := by decide +kernel

private theorem box27686_23_gram1834_run : box27686_23_gram1833_left.bind (run row27686Orientation.signs 13 0x63723270a375537170514031507375a163714371327175317031) = box27686_23_gram1834_run0 :=
  box27686_23_gram1834_run0_eq

private def box27686_23_gram1834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1834_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1834_left : Option (Grid 12) := box27686_23_gram1834_leftRows.map Grid.ofRows
private theorem box27686_23_gram1834_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1834_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1834_left := by decide +kernel

private def box27686_23_gram1834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1834_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1834_right : Option (Grid 12) := box27686_23_gram1834_rightRows.map Grid.ofRows
private theorem box27686_23_gram1834_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1834_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1834_right := by decide +kernel

private def box27686_23_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1834_left.bind (run row27686Orientation.signs 32 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351a051503176213270a94098409740213084a761a5a37587a380a3a653765391436352547153717051a34132a0a675a375a2735273a07375a182a1a471a351a051))).map Grid.toRows)
private def box27686_23_gram1835_run0 : Option (Grid 12) := box27686_23_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1835_run0_eq : (box27686_23_gram1834_left.bind (run row27686Orientation.signs 32 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351a051503176213270a94098409740213084a761a5a37587a380a3a653765391436352547153717051a34132a0a675a375a2735273a07375a182a1a471a351a051)) = box27686_23_gram1835_run0 := by decide +kernel

private def box27686_23_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1835_run0.bind (run row27686Orientation.signs 29 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351))).map Grid.toRows)
private def box27686_23_gram1835_run32 : Option (Grid 12) := box27686_23_gram1835_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1835_run32_eq : (box27686_23_gram1835_run0.bind (run row27686Orientation.signs 29 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351)) = box27686_23_gram1835_run32 := by decide +kernel

private theorem box27686_23_gram1835_run : box27686_23_gram1834_left.bind (run row27686Orientation.signs 61 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351a051503176213270a94098409740213084a761a5a37587a380a3a653765391436352547153717051a34132a0a675a375a2735273a07375a182a1a471a351a051) = box27686_23_gram1835_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351a051503176213270a94098409740213084a761a5a37587a380a3a653765391436352547153717051a34132a0a675a375a2735273a07375a182a1a471a351a051 box27686_23_gram1835_run0_eq (box27686_23_gram1835_run32_eq)

def box27686_23_gram1835 : Tree 12 := .close 61 0x409898b69675807340318621762198a084a082a09540213086b943a79675617587a396a390a38193a9839873a2738073954391439571a3514351a051503176213270a94098409740213084a761a5a37587a380a3a653765391436352547153717051a34132a0a675a375a2735273a07375a182a1a471a351a051
private theorem box27686_23_gram1835_checked : box27686_23_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1834_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1835_run (by decide +kernel)

private def box27686_23_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1834_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_23_gram1836_run0 : Option (Grid 12) := box27686_23_gram1836_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1836_run0_eq : (box27686_23_gram1834_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_23_gram1836_run0 := by decide +kernel

private theorem box27686_23_gram1836_run : box27686_23_gram1834_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_23_gram1836_run0 :=
  box27686_23_gram1836_run0_eq

def box27686_23_gram1836 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_23_gram1836_checked : box27686_23_gram1836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1834_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1836_run (by decide +kernel)

def box27686_23_gram1834 : Tree 12 := .split 13 0x63723270a375537170514031507375a163714371327175317031 1 10 (151290085734442) box27686_23_gram1835 box27686_23_gram1836
private theorem box27686_23_gram1834_checked : box27686_23_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1833_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1834_run box27686_23_gram1834_left_eq box27686_23_gram1834_right_eq box27686_23_gram1835_checked box27686_23_gram1836_checked

private def box27686_23_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1833_right.bind (run row27686Orientation.signs 4 0x507375a153717031))).map Grid.toRows)
private def box27686_23_gram1837_run0 : Option (Grid 12) := box27686_23_gram1837_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1837_run0_eq : (box27686_23_gram1833_right.bind (run row27686Orientation.signs 4 0x507375a153717031)) = box27686_23_gram1837_run0 := by decide +kernel

private theorem box27686_23_gram1837_run : box27686_23_gram1833_right.bind (run row27686Orientation.signs 4 0x507375a153717031) = box27686_23_gram1837_run0 :=
  box27686_23_gram1837_run0_eq

private def box27686_23_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1837_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1837_left : Option (Grid 12) := box27686_23_gram1837_leftRows.map Grid.ofRows
private theorem box27686_23_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1837_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1837_left := by decide +kernel

private def box27686_23_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1837_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1837_right : Option (Grid 12) := box27686_23_gram1837_rightRows.map Grid.ofRows
private theorem box27686_23_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1837_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1837_right := by decide +kernel

private def box27686_23_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1837_left.bind (run row27686Orientation.signs 7 0x765363723270705175a182a1a471))).map Grid.toRows)
private def box27686_23_gram1838_run0 : Option (Grid 12) := box27686_23_gram1838_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1838_run0_eq : (box27686_23_gram1837_left.bind (run row27686Orientation.signs 7 0x765363723270705175a182a1a471)) = box27686_23_gram1838_run0 := by decide +kernel

private theorem box27686_23_gram1838_run : box27686_23_gram1837_left.bind (run row27686Orientation.signs 7 0x765363723270705175a182a1a471) = box27686_23_gram1838_run0 :=
  box27686_23_gram1838_run0_eq

private def box27686_23_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1838_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1838_left : Option (Grid 12) := box27686_23_gram1838_leftRows.map Grid.ofRows
private theorem box27686_23_gram1838_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1838_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1838_left := by decide +kernel

private def box27686_23_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1838_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1838_right : Option (Grid 12) := box27686_23_gram1838_rightRows.map Grid.ofRows
private theorem box27686_23_gram1838_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1838_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1838_right := by decide +kernel

private def box27686_23_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1838_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a653765363529571984097408493a273827352732173807391439043637240313270984084a743a787a38073a37153717031))).map Grid.toRows)
private def box27686_23_gram1839_run0 : Option (Grid 12) := box27686_23_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1839_run0_eq : (box27686_23_gram1838_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a653765363529571984097408493a273827352732173807391439043637240313270984084a743a787a38073a37153717031)) = box27686_23_gram1839_run0 := by decide +kernel

private def box27686_23_gram1839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1839_run0.bind (run row27686Orientation.signs 16 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671))).map Grid.toRows)
private def box27686_23_gram1839_run32 : Option (Grid 12) := box27686_23_gram1839_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1839_run32_eq : (box27686_23_gram1839_run0.bind (run row27686Orientation.signs 16 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671)) = box27686_23_gram1839_run32 := by decide +kernel

private theorem box27686_23_gram1839_run : box27686_23_gram1838_left.bind (run row27686Orientation.signs 48 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a653765363529571984097408493a273827352732173807391439043637240313270984084a743a787a38073a37153717031) = box27686_23_gram1839_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a653765363529571984097408493a273827352732173807391439043637240313270984084a743a787a38073a37153717031 box27686_23_gram1839_run0_eq (box27686_23_gram1839_run32_eq)

def box27686_23_gram1839 : Tree 12 := .close 48 0xa283a273a382826186b996b898b661a59671a6218621762186b961a596759671a621762161a5a62161a581939873a653765363529571984097408493a273827352732173807391439043637240313270984084a743a787a38073a37153717031
private theorem box27686_23_gram1839_checked : box27686_23_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1838_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1839_run (by decide +kernel)

private def box27686_23_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1838_right.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a5819398739571a62198a082a0a940974061a5a27321738073a65376539543914390436352a05150314031327043a787a3527363725471a37153713271705175317031))).map Grid.toRows)
private def box27686_23_gram1840_run0 : Option (Grid 12) := box27686_23_gram1840_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1840_run0_eq : (box27686_23_gram1838_right.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a5819398739571a62198a082a0a940974061a5a27321738073a65376539543914390436352a05150314031327043a787a3527363725471a37153713271705175317031)) = box27686_23_gram1840_run0 := by decide +kernel

private def box27686_23_gram1840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1840_run0.bind (run row27686Orientation.signs 18 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a58193))).map Grid.toRows)
private def box27686_23_gram1840_run32 : Option (Grid 12) := box27686_23_gram1840_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1840_run32_eq : (box27686_23_gram1840_run0.bind (run row27686Orientation.signs 18 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a58193)) = box27686_23_gram1840_run32 := by decide +kernel

private theorem box27686_23_gram1840_run : box27686_23_gram1838_right.bind (run row27686Orientation.signs 50 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a5819398739571a62198a082a0a940974061a5a27321738073a65376539543914390436352a05150314031327043a787a3527363725471a37153713271705175317031) = box27686_23_gram1840_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a5819398739571a62198a082a0a940974061a5a27321738073a65376539543914390436352a05150314031327043a787a3527363725471a37153713271705175317031 box27686_23_gram1840_run0_eq (box27686_23_gram1840_run32_eq)

def box27686_23_gram1840 : Tree 12 := .close 50 0x21a7a283826186b996b898b661a59671a6218621762186b961a59675a621762161a5819398739571a62198a082a0a940974061a5a27321738073a65376539543914390436352a05150314031327043a787a3527363725471a37153713271705175317031
private theorem box27686_23_gram1840_checked : box27686_23_gram1840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1838_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1840_run (by decide +kernel)

def box27686_23_gram1838 : Tree 12 := .split 7 0x765363723270705175a182a1a471 3 7 (72105086089915) box27686_23_gram1839 box27686_23_gram1840
private theorem box27686_23_gram1838_checked : box27686_23_gram1838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1837_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1838_run box27686_23_gram1838_left_eq box27686_23_gram1838_right_eq box27686_23_gram1839_checked box27686_23_gram1840_checked

private def box27686_23_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1837_right.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a653635232a0984084a7a2735273637232a032a787a380a3a27380737653637287a1a351a05150313270974032a79143904353717051a341403143a7a67575a1a471a371))).map Grid.toRows)
private def box27686_23_gram1841_run0 : Option (Grid 12) := box27686_23_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1841_run0_eq : (box27686_23_gram1837_right.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a653635232a0984084a7a2735273637232a032a787a380a3a27380737653637287a1a351a05150313270974032a79143904353717051a341403143a7a67575a1a471a371)) = box27686_23_gram1841_run0 := by decide +kernel

private def box27686_23_gram1841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1841_run0.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a6536352))).map Grid.toRows)
private def box27686_23_gram1841_run32 : Option (Grid 12) := box27686_23_gram1841_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1841_run32_eq : (box27686_23_gram1841_run0.bind (run row27686Orientation.signs 32 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a6536352)) = box27686_23_gram1841_run32 := by decide +kernel

private def box27686_23_gram1841_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1841_run32.bind (run row27686Orientation.signs 6 0x84a761a5807387a1a62161a5))).map Grid.toRows)
private def box27686_23_gram1841_run64 : Option (Grid 12) := box27686_23_gram1841_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1841_run64_eq : (box27686_23_gram1841_run32.bind (run row27686Orientation.signs 6 0x84a761a5807387a1a62161a5)) = box27686_23_gram1841_run64 := by decide +kernel

private theorem box27686_23_gram1841_run : box27686_23_gram1837_right.bind (run row27686Orientation.signs 70 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a653635232a0984084a7a2735273637232a032a787a380a3a27380737653637287a1a351a05150313270974032a79143904353717051a341403143a7a67575a1a471a371) = box27686_23_gram1841_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a653635232a0984084a7a2735273637232a032a787a380a3a27380737653637287a1a351a05150313270974032a79143904353717051a341403143a7a67575a1a471a371 box27686_23_gram1841_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a6536352 box27686_23_gram1841_run32_eq (box27686_23_gram1841_run64_eq))

private def box27686_23_gram1841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1841_run64 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1841_left : Option (Grid 12) := box27686_23_gram1841_leftRows.map Grid.ofRows
private theorem box27686_23_gram1841_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1841_run64 0 0 3 7 (72105086089915) false = box27686_23_gram1841_left := by decide +kernel

private def box27686_23_gram1841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1841_run64 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1841_right : Option (Grid 12) := box27686_23_gram1841_rightRows.map Grid.ofRows
private theorem box27686_23_gram1841_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1841_run64 0 0 3 7 (72105086089915) true = box27686_23_gram1841_right := by decide +kernel

private def box27686_23_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1841_left.bind (run row27686Orientation.signs 31 0x96b898b69873967186217621974086b961a581939873827321739143904396714031a621762132709840974084a743a787a3a27321739143437170313270))).map Grid.toRows)
private def box27686_23_gram1842_run0 : Option (Grid 12) := box27686_23_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1842_run0_eq : (box27686_23_gram1841_left.bind (run row27686Orientation.signs 31 0x96b898b69873967186217621974086b961a581939873827321739143904396714031a621762132709840974084a743a787a3a27321739143437170313270)) = box27686_23_gram1842_run0 := by decide +kernel

private theorem box27686_23_gram1842_run : box27686_23_gram1841_left.bind (run row27686Orientation.signs 31 0x96b898b69873967186217621974086b961a581939873827321739143904396714031a621762132709840974084a743a787a3a27321739143437170313270) = box27686_23_gram1842_run0 :=
  box27686_23_gram1842_run0_eq

def box27686_23_gram1842 : Tree 12 := .close 31 0x96b898b69873967186217621974086b961a581939873827321739143904396714031a621762132709840974084a743a787a3a27321739143437170313270
private theorem box27686_23_gram1842_checked : box27686_23_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1841_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1842_run (by decide +kernel)

private def box27686_23_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1841_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043a35154314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a65396715471637153713271705175317031a621762132a09840))).map Grid.toRows)
private def box27686_23_gram1843_run0 : Option (Grid 12) := box27686_23_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1843_run0_eq : (box27686_23_gram1841_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043a35154314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a65396715471637153713271705175317031a621762132a09840)) = box27686_23_gram1843_run0 := by decide +kernel

private def box27686_23_gram1843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1843_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043))).map Grid.toRows)
private def box27686_23_gram1843_run32 : Option (Grid 12) := box27686_23_gram1843_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1843_run32_eq : (box27686_23_gram1843_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043)) = box27686_23_gram1843_run32 := by decide +kernel

private theorem box27686_23_gram1843_run : box27686_23_gram1841_right.bind (run row27686Orientation.signs 55 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043a35154314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a65396715471637153713271705175317031a621762132a09840) = box27686_23_gram1843_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043a35154314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a65396715471637153713271705175317031a621762132a09840 box27686_23_gram1843_run0_eq (box27686_23_gram1843_run32_eq)

def box27686_23_gram1843 : Tree 12 := .close 55 0x63b8b39898b6637598739671862176219740213086b996b832a798b661a5967587a3819398738273954391439043a35154314031a62186217621327098409740213086b943a732a761a587a38193a27382738073a65396715471637153713271705175317031a621762132a09840
private theorem box27686_23_gram1843_checked : box27686_23_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1841_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1843_run (by decide +kernel)

def box27686_23_gram1841 : Tree 12 := .split 70 0x84a761a5807387a1a62161a58193a2732173a62132a0984084a761a5a2732173807387a1a62132a061a58193a2732173a62132a0984084a761a5849387a1a62161a58193a2732173a653635232a0984084a7a2735273637232a032a787a380a3a27380737653637287a1a351a05150313270974032a79143904353717051a341403143a7a67575a1a471a371 3 7 (72105086089915) box27686_23_gram1842 box27686_23_gram1843
private theorem box27686_23_gram1841_checked : box27686_23_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1837_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1841_run box27686_23_gram1841_left_eq box27686_23_gram1841_right_eq box27686_23_gram1842_checked box27686_23_gram1843_checked

def box27686_23_gram1837 : Tree 12 := .split 4 0x507375a153717031 1 10 (151290085734442) box27686_23_gram1838 box27686_23_gram1841
private theorem box27686_23_gram1837_checked : box27686_23_gram1837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1833_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1837_run box27686_23_gram1837_left_eq box27686_23_gram1837_right_eq box27686_23_gram1838_checked box27686_23_gram1841_checked

def box27686_23_gram1833 : Tree 12 := .split 1 0x9753 1 7 (-82972851789727) box27686_23_gram1834 box27686_23_gram1837
private theorem box27686_23_gram1833_checked : box27686_23_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1832_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1833_run box27686_23_gram1833_left_eq box27686_23_gram1833_right_eq box27686_23_gram1834_checked box27686_23_gram1837_checked

private def box27686_23_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1832_right.bind (run row27686Orientation.signs 4 0x5073975332717531))).map Grid.toRows)
private def box27686_23_gram1844_run0 : Option (Grid 12) := box27686_23_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1844_run0_eq : (box27686_23_gram1832_right.bind (run row27686Orientation.signs 4 0x5073975332717531)) = box27686_23_gram1844_run0 := by decide +kernel

private theorem box27686_23_gram1844_run : box27686_23_gram1832_right.bind (run row27686Orientation.signs 4 0x5073975332717531) = box27686_23_gram1844_run0 :=
  box27686_23_gram1844_run0_eq

private def box27686_23_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1844_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1844_left : Option (Grid 12) := box27686_23_gram1844_leftRows.map Grid.ofRows
private theorem box27686_23_gram1844_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1844_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1844_left := by decide +kernel

private def box27686_23_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1844_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1844_right : Option (Grid 12) := box27686_23_gram1844_rightRows.map Grid.ofRows
private theorem box27686_23_gram1844_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1844_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1844_right := by decide +kernel

private def box27686_23_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1844_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_23_gram1845_run0 : Option (Grid 12) := box27686_23_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1845_run0_eq : (box27686_23_gram1844_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_23_gram1845_run0 := by decide +kernel

private theorem box27686_23_gram1845_run : box27686_23_gram1844_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_23_gram1845_run0 :=
  box27686_23_gram1845_run0_eq

def box27686_23_gram1845 : Tree 12 := .close 2 0xa7517531
private theorem box27686_23_gram1845_checked : box27686_23_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1844_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1845_run (by decide +kernel)

private def box27686_23_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1844_right.bind (run row27686Orientation.signs 11 0x6372327076536372705150313270807375a153717031))).map Grid.toRows)
private def box27686_23_gram1846_run0 : Option (Grid 12) := box27686_23_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1846_run0_eq : (box27686_23_gram1844_right.bind (run row27686Orientation.signs 11 0x6372327076536372705150313270807375a153717031)) = box27686_23_gram1846_run0 := by decide +kernel

private theorem box27686_23_gram1846_run : box27686_23_gram1844_right.bind (run row27686Orientation.signs 11 0x6372327076536372705150313270807375a153717031) = box27686_23_gram1846_run0 :=
  box27686_23_gram1846_run0_eq

private def box27686_23_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1846_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1846_left : Option (Grid 12) := box27686_23_gram1846_leftRows.map Grid.ofRows
private theorem box27686_23_gram1846_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1846_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1846_left := by decide +kernel

private def box27686_23_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1846_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1846_right : Option (Grid 12) := box27686_23_gram1846_rightRows.map Grid.ofRows
private theorem box27686_23_gram1846_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1846_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1846_right := by decide +kernel

private def box27686_23_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1846_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a45154314031762198409740213084a743a761a587a3a273a6537653914390436352a451a3514351a051543150314031327043a7a375527354715371705175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1847_run0 : Option (Grid 12) := box27686_23_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1847_run0_eq : (box27686_23_gram1846_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a45154314031762198409740213084a743a761a587a3a273a6537653914390436352a451a3514351a051543150314031327043a7a375527354715371705175a1a471a371)) = box27686_23_gram1847_run0 := by decide +kernel

private def box27686_23_gram1847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1847_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a4515431))).map Grid.toRows)
private def box27686_23_gram1847_run32 : Option (Grid 12) := box27686_23_gram1847_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1847_run32_eq : (box27686_23_gram1847_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a4515431)) = box27686_23_gram1847_run32 := by decide +kernel

private def box27686_23_gram1847_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1847_run32.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6637598439671862186b9))).map Grid.toRows)
private def box27686_23_gram1847_run64 : Option (Grid 12) := box27686_23_gram1847_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1847_run64_eq : (box27686_23_gram1847_run32.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6637598439671862186b9)) = box27686_23_gram1847_run64 := by decide +kernel

private theorem box27686_23_gram1847_run : box27686_23_gram1846_left.bind (run row27686Orientation.signs 73 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a45154314031762198409740213084a743a761a587a3a273a6537653914390436352a451a3514351a051543150314031327043a7a375527354715371705175a1a471a371) = box27686_23_gram1847_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a45154314031762198409740213084a743a761a587a3a273a6537653914390436352a451a3514351a051543150314031327043a7a375527354715371705175a1a471a371 box27686_23_gram1847_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a4515431 box27686_23_gram1847_run32_eq (box27686_23_gram1847_run64_eq))

def box27686_23_gram1847 : Tree 12 := .close 73 0x63b996b8b39898b6637598439671862186b996b884a798b661a58732a671967182618621762186b961a5967581939843a621762184a082a09840974084a743a76175849380739543914390439571a45154314031762198409740213084a743a761a587a3a273a6537653914390436352a451a3514351a051543150314031327043a7a375527354715371705175a1a471a371
private theorem box27686_23_gram1847_checked : box27686_23_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1846_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1847_run (by decide +kernel)

private def box27686_23_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1846_right.bind (run row27686Orientation.signs 12 0x41a771a5a175a4517531543143a771a5a37575a1a471a351))).map Grid.toRows)
private def box27686_23_gram1848_run0 : Option (Grid 12) := box27686_23_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1848_run0_eq : (box27686_23_gram1846_right.bind (run row27686Orientation.signs 12 0x41a771a5a175a4517531543143a771a5a37575a1a471a351)) = box27686_23_gram1848_run0 := by decide +kernel

private theorem box27686_23_gram1848_run : box27686_23_gram1846_right.bind (run row27686Orientation.signs 12 0x41a771a5a175a4517531543143a771a5a37575a1a471a351) = box27686_23_gram1848_run0 :=
  box27686_23_gram1848_run0_eq

def box27686_23_gram1848 : Tree 12 := .close 12 0x41a771a5a175a4517531543143a771a5a37575a1a471a351
private theorem box27686_23_gram1848_checked : box27686_23_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1846_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1848_run (by decide +kernel)

def box27686_23_gram1846 : Tree 12 := .split 11 0x6372327076536372705150313270807375a153717031 1 10 (151290085734442) box27686_23_gram1847 box27686_23_gram1848
private theorem box27686_23_gram1846_checked : box27686_23_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1844_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1846_run box27686_23_gram1846_left_eq box27686_23_gram1846_right_eq box27686_23_gram1847_checked box27686_23_gram1848_checked

def box27686_23_gram1844 : Tree 12 := .split 4 0x5073975332717531 1 7 (-82972851789727) box27686_23_gram1845 box27686_23_gram1846
private theorem box27686_23_gram1844_checked : box27686_23_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1832_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1844_run box27686_23_gram1844_left_eq box27686_23_gram1844_right_eq box27686_23_gram1845_checked box27686_23_gram1846_checked

def box27686_23_gram1832 : Tree 12 := .split 1 0x75a1 3 7 (78023174260863) box27686_23_gram1833 box27686_23_gram1844
theorem box27686_23_gram1832_checked : box27686_23_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1816_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1832_run box27686_23_gram1832_left_eq box27686_23_gram1832_right_eq box27686_23_gram1833_checked box27686_23_gram1844_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
