module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram128_right.bind (run row30498Orientation.signs 12 0x42a664baba7575baba75712075bab497ba75b762b7a5b2a5))).map Grid.toRows)
private def box30498_13_gram168_run0 : Option (Grid 12) := box30498_13_gram168_run0Rows.map Grid.ofRows
private theorem box30498_13_gram168_run0_eq : (box30498_13_gram128_right.bind (run row30498Orientation.signs 12 0x42a664baba7575baba75712075bab497ba75b762b7a5b2a5)) = box30498_13_gram168_run0 := by decide +kernel

private theorem box30498_13_gram168_run : box30498_13_gram128_right.bind (run row30498Orientation.signs 12 0x42a664baba7575baba75712075bab497ba75b762b7a5b2a5) = box30498_13_gram168_run0 :=
  box30498_13_gram168_run0_eq

private def box30498_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram168_run0 0 0 2 10 (-82387224324217) false).map Grid.toRows)
private def box30498_13_gram168_left : Option (Grid 12) := box30498_13_gram168_leftRows.map Grid.ofRows
private theorem box30498_13_gram168_left_eq : splitChild? row30498Orientation.signs box30498_13_gram168_run0 0 0 2 10 (-82387224324217) false = box30498_13_gram168_left := by decide +kernel

private def box30498_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram168_run0 0 0 2 10 (-82387224324217) true).map Grid.toRows)
private def box30498_13_gram168_right : Option (Grid 12) := box30498_13_gram168_rightRows.map Grid.ofRows
private theorem box30498_13_gram168_right_eq : splitChild? row30498Orientation.signs box30498_13_gram168_run0 0 0 2 10 (-82387224324217) true = box30498_13_gram168_right := by decide +kernel

private def box30498_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram168_left.bind (run row30498Orientation.signs 18 0x60a46072a0424051504164ba42ba42a640a6b2a5647576a265a254a250a2a082a072ba52))).map Grid.toRows)
private def box30498_13_gram169_run0 : Option (Grid 12) := box30498_13_gram169_run0Rows.map Grid.ofRows
private theorem box30498_13_gram169_run0_eq : (box30498_13_gram168_left.bind (run row30498Orientation.signs 18 0x60a46072a0424051504164ba42ba42a640a6b2a5647576a265a254a250a2a082a072ba52)) = box30498_13_gram169_run0 := by decide +kernel

private theorem box30498_13_gram169_run : box30498_13_gram168_left.bind (run row30498Orientation.signs 18 0x60a46072a0424051504164ba42ba42a640a6b2a5647576a265a254a250a2a082a072ba52) = box30498_13_gram169_run0 :=
  box30498_13_gram169_run0_eq

def box30498_13_gram169 : Tree 12 := .close 18 0x60a46072a0424051504164ba42ba42a640a6b2a5647576a265a254a250a2a082a072ba52
private theorem box30498_13_gram169_checked : box30498_13_gram169.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram168_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram169_run (by decide +kernel)

private def box30498_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram168_right.bind (run row30498Orientation.signs 22 0x70a2a08282b5b8a0807387a2b0a270a2a08282b5b8a0807387a275ba64ba87b582b5b8a5b8a2b0a2a072ba62))).map Grid.toRows)
private def box30498_13_gram170_run0 : Option (Grid 12) := box30498_13_gram170_run0Rows.map Grid.ofRows
private theorem box30498_13_gram170_run0_eq : (box30498_13_gram168_right.bind (run row30498Orientation.signs 22 0x70a2a08282b5b8a0807387a2b0a270a2a08282b5b8a0807387a275ba64ba87b582b5b8a5b8a2b0a2a072ba62)) = box30498_13_gram170_run0 := by decide +kernel

private theorem box30498_13_gram170_run : box30498_13_gram168_right.bind (run row30498Orientation.signs 22 0x70a2a08282b5b8a0807387a2b0a270a2a08282b5b8a0807387a275ba64ba87b582b5b8a5b8a2b0a2a072ba62) = box30498_13_gram170_run0 :=
  box30498_13_gram170_run0_eq

private def box30498_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram170_run0 0 0 5 10 (119612565646531) false).map Grid.toRows)
private def box30498_13_gram170_left : Option (Grid 12) := box30498_13_gram170_leftRows.map Grid.ofRows
private theorem box30498_13_gram170_left_eq : splitChild? row30498Orientation.signs box30498_13_gram170_run0 0 0 5 10 (119612565646531) false = box30498_13_gram170_left := by decide +kernel

private def box30498_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram170_run0 0 0 5 10 (119612565646531) true).map Grid.toRows)
private def box30498_13_gram170_right : Option (Grid 12) := box30498_13_gram170_rightRows.map Grid.ofRows
private theorem box30498_13_gram170_right_eq : splitChild? row30498Orientation.signs box30498_13_gram170_run0 0 0 5 10 (119612565646531) true = box30498_13_gram170_right := by decide +kernel

private def box30498_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram170_left.bind (run row30498Orientation.signs 2 0x82b5b8a5))).map Grid.toRows)
private def box30498_13_gram171_run0 : Option (Grid 12) := box30498_13_gram171_run0Rows.map Grid.ofRows
private theorem box30498_13_gram171_run0_eq : (box30498_13_gram170_left.bind (run row30498Orientation.signs 2 0x82b5b8a5)) = box30498_13_gram171_run0 := by decide +kernel

private theorem box30498_13_gram171_run : box30498_13_gram170_left.bind (run row30498Orientation.signs 2 0x82b5b8a5) = box30498_13_gram171_run0 :=
  box30498_13_gram171_run0_eq

private def box30498_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram171_run0 0 0 2 10 (-76916731102028) false).map Grid.toRows)
private def box30498_13_gram171_left : Option (Grid 12) := box30498_13_gram171_leftRows.map Grid.ofRows
private theorem box30498_13_gram171_left_eq : splitChild? row30498Orientation.signs box30498_13_gram171_run0 0 0 2 10 (-76916731102028) false = box30498_13_gram171_left := by decide +kernel

private def box30498_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram171_run0 0 0 2 10 (-76916731102028) true).map Grid.toRows)
private def box30498_13_gram171_right : Option (Grid 12) := box30498_13_gram171_rightRows.map Grid.ofRows
private theorem box30498_13_gram171_right_eq : splitChild? row30498Orientation.signs box30498_13_gram171_run0 0 0 2 10 (-76916731102028) true = box30498_13_gram171_right := by decide +kernel

private def box30498_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram171_left.bind (run row30498Orientation.signs 30 0x504150a840a6807387a254a260a2a042405142a042a640a682b5b8a542a5647554a2ba525471405171b050a842a665a254a2b0a270a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram172_run0 : Option (Grid 12) := box30498_13_gram172_run0Rows.map Grid.ofRows
private theorem box30498_13_gram172_run0_eq : (box30498_13_gram171_left.bind (run row30498Orientation.signs 30 0x504150a840a6807387a254a260a2a042405142a042a640a682b5b8a542a5647554a2ba525471405171b050a842a665a254a2b0a270a250a2a082a072)) = box30498_13_gram172_run0 := by decide +kernel

private theorem box30498_13_gram172_run : box30498_13_gram171_left.bind (run row30498Orientation.signs 30 0x504150a840a6807387a254a260a2a042405142a042a640a682b5b8a542a5647554a2ba525471405171b050a842a665a254a2b0a270a250a2a082a072) = box30498_13_gram172_run0 :=
  box30498_13_gram172_run0_eq

def box30498_13_gram172 : Tree 12 := .close 30 0x504150a840a6807387a254a260a2a042405142a042a640a682b5b8a542a5647554a2ba525471405171b050a842a665a254a2b0a270a250a2a082a072
private theorem box30498_13_gram172_checked : box30498_13_gram172.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram171_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram172_run (by decide +kernel)

private def box30498_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram171_right.bind (run row30498Orientation.signs 32 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2a082547140515041a1b071b065a754a740a682b5b8a587a5ba75a975b17575a275a842a6647587a25062547171b075a882a587a276a265a2b0a270a2a072ba62))).map Grid.toRows)
private def box30498_13_gram173_run0 : Option (Grid 12) := box30498_13_gram173_run0Rows.map Grid.ofRows
private theorem box30498_13_gram173_run0_eq : (box30498_13_gram171_right.bind (run row30498Orientation.signs 32 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2a082547140515041a1b071b065a754a740a682b5b8a587a5ba75a975b17575a275a842a6647587a25062547171b075a882a587a276a265a2b0a270a2a072ba62)) = box30498_13_gram173_run0 := by decide +kernel

private def box30498_13_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram173_run0.bind (run row30498Orientation.signs 14 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2))).map Grid.toRows)
private def box30498_13_gram173_run32 : Option (Grid 12) := box30498_13_gram173_run32Rows.map Grid.ofRows
private theorem box30498_13_gram173_run32_eq : (box30498_13_gram173_run0.bind (run row30498Orientation.signs 14 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2)) = box30498_13_gram173_run32 := by decide +kernel

private theorem box30498_13_gram173_run : box30498_13_gram171_right.bind (run row30498Orientation.signs 46 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2a082547140515041a1b071b065a754a740a682b5b8a587a5ba75a975b17575a275a842a6647587a25062547171b075a882a587a276a265a2b0a270a2a072ba62) = box30498_13_gram173_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2a082547140515041a1b071b065a754a740a682b5b8a587a5ba75a975b17575a275a842a6647587a25062547171b075a882a587a276a265a2b0a270a2a072ba62 box30498_13_gram173_run0_eq (box30498_13_gram173_run32_eq)

private def box30498_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram173_run32 0 0 5 10 (115849808828391) false).map Grid.toRows)
private def box30498_13_gram173_left : Option (Grid 12) := box30498_13_gram173_leftRows.map Grid.ofRows
private theorem box30498_13_gram173_left_eq : splitChild? row30498Orientation.signs box30498_13_gram173_run32 0 0 5 10 (115849808828391) false = box30498_13_gram173_left := by decide +kernel

private def box30498_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram173_run32 0 0 5 10 (115849808828391) true).map Grid.toRows)
private def box30498_13_gram173_right : Option (Grid 12) := box30498_13_gram173_rightRows.map Grid.ofRows
private theorem box30498_13_gram173_right_eq : splitChild? row30498Orientation.signs box30498_13_gram173_run32 0 0 5 10 (115849808828391) true = box30498_13_gram173_right := by decide +kernel

private def box30498_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram173_left.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a04254714051a1b071b06480428092ba50a871a5b175716561a4a154807384a2b0a2a082a9425471405171b06480428092ba54a787a584a582a5ba75b17575a265a2a942))).map Grid.toRows)
private def box30498_13_gram174_run0 : Option (Grid 12) := box30498_13_gram174_run0Rows.map Grid.ofRows
private theorem box30498_13_gram174_run0_eq : (box30498_13_gram173_left.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a04254714051a1b071b06480428092ba50a871a5b175716561a4a154807384a2b0a2a082a9425471405171b06480428092ba54a787a584a582a5ba75b17575a265a2a942)) = box30498_13_gram174_run0 := by decide +kernel

private def box30498_13_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram174_run0.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a0425471))).map Grid.toRows)
private def box30498_13_gram174_run32 : Option (Grid 12) := box30498_13_gram174_run32Rows.map Grid.ofRows
private theorem box30498_13_gram174_run32_eq : (box30498_13_gram174_run0.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a0425471)) = box30498_13_gram174_run32 := by decide +kernel

private def box30498_13_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram174_run32.bind (run row30498Orientation.signs 22 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a4))).map Grid.toRows)
private def box30498_13_gram174_run64 : Option (Grid 12) := box30498_13_gram174_run64Rows.map Grid.ofRows
private theorem box30498_13_gram174_run64_eq : (box30498_13_gram174_run32.bind (run row30498Orientation.signs 22 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a4)) = box30498_13_gram174_run64 := by decide +kernel

private theorem box30498_13_gram174_run : box30498_13_gram173_left.bind (run row30498Orientation.signs 86 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a04254714051a1b071b06480428092ba50a871a5b175716561a4a154807384a2b0a2a082a9425471405171b06480428092ba54a787a584a582a5ba75b17575a265a2a942) = box30498_13_gram174_run64 :=
  run_from_eq row30498Orientation.signs 32 54 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a04254714051a1b071b06480428092ba50a871a5b175716561a4a154807384a2b0a2a082a9425471405171b06480428092ba54a787a584a582a5ba75b17575a265a2a942 box30498_13_gram174_run0_eq (run_from_eq row30498Orientation.signs 32 22 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a0425471 box30498_13_gram174_run32_eq (box30498_13_gram174_run64_eq))

def box30498_13_gram174 : Tree 12 := .close 86 0x821081a521a5a1b4215050a8b497b1759783b4a29842a042405150414280712092ba50a821a5716561a421a49274a154978384a270a24082a9429842a04254714051a1b04280712092ba50a821a5b175716561a421a49274a154978384a2b0a270a2a082a9429842a04254714051a1b071b06480428092ba50a871a5b175716561a4a154807384a2b0a2a082a9425471405171b06480428092ba54a787a584a582a5ba75b17575a265a2a942
private theorem box30498_13_gram174_checked : box30498_13_gram174.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram174_run (by decide +kernel)

private def box30498_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram173_right.bind (run row30498Orientation.signs 32 0x10424251405121802140541050a840a682b5b8a581a5ba75a154807387a260a2b762a042547140515041712054a782b5b8a5b7a587a5b2a582a542a521a5716561a421a4a15475a265a254a250a2ba52))).map Grid.toRows)
private def box30498_13_gram175_run0 : Option (Grid 12) := box30498_13_gram175_run0Rows.map Grid.ofRows
private theorem box30498_13_gram175_run0_eq : (box30498_13_gram173_right.bind (run row30498Orientation.signs 32 0x10424251405121802140541050a840a682b5b8a581a5ba75a154807387a260a2b762a042547140515041712054a782b5b8a5b7a587a5b2a582a542a521a5716561a421a4a15475a265a254a250a2ba52)) = box30498_13_gram175_run0 := by decide +kernel

private def box30498_13_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram175_run0.bind (run row30498Orientation.signs 8 0x10424251405121802140541050a840a6))).map Grid.toRows)
private def box30498_13_gram175_run32 : Option (Grid 12) := box30498_13_gram175_run32Rows.map Grid.ofRows
private theorem box30498_13_gram175_run32_eq : (box30498_13_gram175_run0.bind (run row30498Orientation.signs 8 0x10424251405121802140541050a840a6)) = box30498_13_gram175_run32 := by decide +kernel

private theorem box30498_13_gram175_run : box30498_13_gram173_right.bind (run row30498Orientation.signs 40 0x10424251405121802140541050a840a682b5b8a581a5ba75a154807387a260a2b762a042547140515041712054a782b5b8a5b7a587a5b2a582a542a521a5716561a421a4a15475a265a254a250a2ba52) = box30498_13_gram175_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x10424251405121802140541050a840a682b5b8a581a5ba75a154807387a260a2b762a042547140515041712054a782b5b8a5b7a587a5b2a582a542a521a5716561a421a4a15475a265a254a250a2ba52 box30498_13_gram175_run0_eq (box30498_13_gram175_run32_eq)

def box30498_13_gram175 : Tree 12 := .close 40 0x10424251405121802140541050a840a682b5b8a581a5ba75a154807387a260a2b762a042547140515041712054a782b5b8a5b7a587a5b2a582a542a521a5716561a421a4a15475a265a254a250a2ba52
private theorem box30498_13_gram175_checked : box30498_13_gram175.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram173_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram175_run (by decide +kernel)

def box30498_13_gram173 : Tree 12 := .split 46 0x92ba5471a1b071b042a042a5b175617561a4807387a286a2b0a270a2a082547140515041a1b071b065a754a740a682b5b8a587a5ba75a975b17575a275a842a6647587a25062547171b075a882a587a276a265a2b0a270a2a072ba62 5 10 (115849808828391) box30498_13_gram174 box30498_13_gram175
private theorem box30498_13_gram173_checked : box30498_13_gram173.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram171_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram173_run box30498_13_gram173_left_eq box30498_13_gram173_right_eq box30498_13_gram174_checked box30498_13_gram175_checked

def box30498_13_gram171 : Tree 12 := .split 2 0x82b5b8a5 2 10 (-76916731102028) box30498_13_gram172 box30498_13_gram173
private theorem box30498_13_gram171_checked : box30498_13_gram171.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram170_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram171_run box30498_13_gram171_left_eq box30498_13_gram171_right_eq box30498_13_gram172_checked box30498_13_gram173_checked

private def box30498_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram170_right.bind (run row30498Orientation.signs 32 0x506450a26052504254714051754171b064a071baa0b754a742a640a6b175a15465b2b0a270a2a082b762ba52b05254714051a1b071b075ba64ba42ba50a854a782b5b8a5b7a5b2a565a2b0a250a2ba52))).map Grid.toRows)
private def box30498_13_gram176_run0 : Option (Grid 12) := box30498_13_gram176_run0Rows.map Grid.ofRows
private theorem box30498_13_gram176_run0_eq : (box30498_13_gram170_right.bind (run row30498Orientation.signs 32 0x506450a26052504254714051754171b064a071baa0b754a742a640a6b175a15465b2b0a270a2a082b762ba52b05254714051a1b071b075ba64ba42ba50a854a782b5b8a5b7a5b2a565a2b0a250a2ba52)) = box30498_13_gram176_run0 := by decide +kernel

private def box30498_13_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram176_run0.bind (run row30498Orientation.signs 8 0x506450a26052504254714051754171b0))).map Grid.toRows)
private def box30498_13_gram176_run32 : Option (Grid 12) := box30498_13_gram176_run32Rows.map Grid.ofRows
private theorem box30498_13_gram176_run32_eq : (box30498_13_gram176_run0.bind (run row30498Orientation.signs 8 0x506450a26052504254714051754171b0)) = box30498_13_gram176_run32 := by decide +kernel

private theorem box30498_13_gram176_run : box30498_13_gram170_right.bind (run row30498Orientation.signs 40 0x506450a26052504254714051754171b064a071baa0b754a742a640a6b175a15465b2b0a270a2a082b762ba52b05254714051a1b071b075ba64ba42ba50a854a782b5b8a5b7a5b2a565a2b0a250a2ba52) = box30498_13_gram176_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x506450a26052504254714051754171b064a071baa0b754a742a640a6b175a15465b2b0a270a2a082b762ba52b05254714051a1b071b075ba64ba42ba50a854a782b5b8a5b7a5b2a565a2b0a250a2ba52 box30498_13_gram176_run0_eq (box30498_13_gram176_run32_eq)

def box30498_13_gram176 : Tree 12 := .close 40 0x506450a26052504254714051754171b064a071baa0b754a742a640a6b175a15465b2b0a270a2a082b762ba52b05254714051a1b071b075ba64ba42ba50a854a782b5b8a5b7a5b2a565a2b0a250a2ba52
private theorem box30498_13_gram176_checked : box30498_13_gram176.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram176_run (by decide +kernel)

def box30498_13_gram170 : Tree 12 := .split 22 0x70a2a08282b5b8a0807387a2b0a270a2a08282b5b8a0807387a275ba64ba87b582b5b8a5b8a2b0a2a072ba62 5 10 (119612565646531) box30498_13_gram171 box30498_13_gram176
private theorem box30498_13_gram170_checked : box30498_13_gram170.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram168_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram170_run box30498_13_gram170_left_eq box30498_13_gram170_right_eq box30498_13_gram171_checked box30498_13_gram176_checked

def box30498_13_gram168 : Tree 12 := .split 12 0x42a664baba7575baba75712075bab497ba75b762b7a5b2a5 2 10 (-82387224324217) box30498_13_gram169 box30498_13_gram170
theorem box30498_13_gram168_checked : box30498_13_gram168.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram168_run box30498_13_gram168_left_eq box30498_13_gram168_right_eq box30498_13_gram169_checked box30498_13_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
