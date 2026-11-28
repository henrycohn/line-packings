module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1878_right.bind (run row27686Orientation.signs 2 0xa27354a1))).map Grid.toRows)
private def box27686_28_gram1898_run0 : Option (Grid 12) := box27686_28_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1898_run0_eq : (box27686_28_gram1878_right.bind (run row27686Orientation.signs 2 0xa27354a1)) = box27686_28_gram1898_run0 := by decide +kernel

private theorem box27686_28_gram1898_run : box27686_28_gram1878_right.bind (run row27686Orientation.signs 2 0xa27354a1) = box27686_28_gram1898_run0 :=
  box27686_28_gram1898_run0_eq

private def box27686_28_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1898_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1898_left : Option (Grid 12) := box27686_28_gram1898_leftRows.map Grid.ofRows
private theorem box27686_28_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1898_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1898_left := by decide +kernel

private def box27686_28_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1898_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1898_right : Option (Grid 12) := box27686_28_gram1898_rightRows.map Grid.ofRows
private theorem box27686_28_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1898_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1898_right := by decide +kernel

private def box27686_28_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1898_left.bind (run row27686Orientation.signs 7 0xa05184a787a15471507375a1a471))).map Grid.toRows)
private def box27686_28_gram1899_run0 : Option (Grid 12) := box27686_28_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1899_run0_eq : (box27686_28_gram1898_left.bind (run row27686Orientation.signs 7 0xa05184a787a15471507375a1a471)) = box27686_28_gram1899_run0 := by decide +kernel

private theorem box27686_28_gram1899_run : box27686_28_gram1898_left.bind (run row27686Orientation.signs 7 0xa05184a787a15471507375a1a471) = box27686_28_gram1899_run0 :=
  box27686_28_gram1899_run0_eq

private def box27686_28_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1899_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1899_left : Option (Grid 12) := box27686_28_gram1899_leftRows.map Grid.ofRows
private theorem box27686_28_gram1899_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1899_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1899_left := by decide +kernel

private def box27686_28_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1899_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1899_right : Option (Grid 12) := box27686_28_gram1899_rightRows.map Grid.ofRows
private theorem box27686_28_gram1899_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1899_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1899_right := by decide +kernel

private def box27686_28_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1899_left.bind (run row27686Orientation.signs 18 0x7653637284a02130807376534031327043a732a787a391436372a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram1900_run0 : Option (Grid 12) := box27686_28_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1900_run0_eq : (box27686_28_gram1899_left.bind (run row27686Orientation.signs 18 0x7653637284a02130807376534031327043a732a787a391436372a072a371537143717031)) = box27686_28_gram1900_run0 := by decide +kernel

private theorem box27686_28_gram1900_run : box27686_28_gram1899_left.bind (run row27686Orientation.signs 18 0x7653637284a02130807376534031327043a732a787a391436372a072a371537143717031) = box27686_28_gram1900_run0 :=
  box27686_28_gram1900_run0_eq

private def box27686_28_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1900_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1900_left : Option (Grid 12) := box27686_28_gram1900_leftRows.map Grid.ofRows
private theorem box27686_28_gram1900_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1900_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1900_left := by decide +kernel

private def box27686_28_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1900_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1900_right : Option (Grid 12) := box27686_28_gram1900_rightRows.map Grid.ofRows
private theorem box27686_28_gram1900_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1900_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1900_right := by decide +kernel

private def box27686_28_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1900_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b8967586756175978386217621984061a5765363529571a62184a084938573827352738073914390436372615252a15371a2719541403121a0984043a787a35273a0737653637275a154a1a471a371a271))).map Grid.toRows)
private def box27686_28_gram1901_run0 : Option (Grid 12) := box27686_28_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1901_run0_eq : (box27686_28_gram1900_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b8967586756175978386217621984061a5765363529571a62184a084938573827352738073914390436372615252a15371a2719541403121a0984043a787a35273a0737653637275a154a1a471a371a271)) = box27686_28_gram1901_run0 := by decide +kernel

private def box27686_28_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1901_run0.bind (run row27686Orientation.signs 15 0x96b898b696758671762186b996b8967586756175978386217621984061a5))).map Grid.toRows)
private def box27686_28_gram1901_run32 : Option (Grid 12) := box27686_28_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1901_run32_eq : (box27686_28_gram1901_run0.bind (run row27686Orientation.signs 15 0x96b898b696758671762186b996b8967586756175978386217621984061a5)) = box27686_28_gram1901_run32 := by decide +kernel

private theorem box27686_28_gram1901_run : box27686_28_gram1900_left.bind (run row27686Orientation.signs 47 0x96b898b696758671762186b996b8967586756175978386217621984061a5765363529571a62184a084938573827352738073914390436372615252a15371a2719541403121a0984043a787a35273a0737653637275a154a1a471a371a271) = box27686_28_gram1901_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b696758671762186b996b8967586756175978386217621984061a5765363529571a62184a084938573827352738073914390436372615252a15371a2719541403121a0984043a787a35273a0737653637275a154a1a471a371a271 box27686_28_gram1901_run0_eq (box27686_28_gram1901_run32_eq)

def box27686_28_gram1901 : Tree 12 := .close 47 0x96b898b696758671762186b996b8967586756175978386217621984061a5765363529571a62184a084938573827352738073914390436372615252a15371a2719541403121a0984043a787a35273a0737653637275a154a1a471a371a271
private theorem box27686_28_gram1901_checked : box27686_28_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1900_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1901_run (by decide +kernel)

private def box27686_28_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1900_right.bind (run row27686Orientation.signs 32 0x98b6967586717621984086b996b896758675617595718621762184a082a09840974061a5857380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1902_run0 : Option (Grid 12) := box27686_28_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1902_run0_eq : (box27686_28_gram1900_right.bind (run row27686Orientation.signs 32 0x98b6967586717621984086b996b896758675617595718621762184a082a09840974061a5857380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371)) = box27686_28_gram1902_run0 := by decide +kernel

private def box27686_28_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1902_run0.bind (run row27686Orientation.signs 11 0x98b6967586717621984086b996b89675867561759571))).map Grid.toRows)
private def box27686_28_gram1902_run32 : Option (Grid 12) := box27686_28_gram1902_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1902_run32_eq : (box27686_28_gram1902_run0.bind (run row27686Orientation.signs 11 0x98b6967586717621984086b996b89675867561759571)) = box27686_28_gram1902_run32 := by decide +kernel

private theorem box27686_28_gram1902_run : box27686_28_gram1900_right.bind (run row27686Orientation.signs 43 0x98b6967586717621984086b996b896758675617595718621762184a082a09840974061a5857380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371) = box27686_28_gram1902_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967586717621984086b996b896758675617595718621762184a082a09840974061a5857380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371 box27686_28_gram1902_run0_eq (box27686_28_gram1902_run32_eq)

def box27686_28_gram1902 : Tree 12 := .close 43 0x98b6967586717621984086b996b896758675617595718621762184a082a09840974061a5857380739753a653765391439043635252a15371a2719541403184a0213043a732a787a35273a073637275a154a1a471a371
private theorem box27686_28_gram1902_checked : box27686_28_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1900_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1902_run (by decide +kernel)

def box27686_28_gram1900 : Tree 12 := .split 18 0x7653637284a02130807376534031327043a732a787a391436372a072a371537143717031 1 10 (113325084851051) box27686_28_gram1901 box27686_28_gram1902
private theorem box27686_28_gram1900_checked : box27686_28_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1899_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1900_run box27686_28_gram1900_left_eq box27686_28_gram1900_right_eq box27686_28_gram1901_checked box27686_28_gram1902_checked

private def box27686_28_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1899_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762186b996756175762161a576a2a6219840615252a19571a27184a097402130827352738073975391439043954154314031327043a732a787a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_28_gram1903_run0 : Option (Grid 12) := box27686_28_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1903_run0_eq : (box27686_28_gram1899_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762186b996756175762161a576a2a6219840615252a19571a27184a097402130827352738073975391439043954154314031327043a732a787a3a0739143a371537143717031)) = box27686_28_gram1903_run0 := by decide +kernel

private def box27686_28_gram1903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1903_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561758671762186b99675))).map Grid.toRows)
private def box27686_28_gram1903_run32 : Option (Grid 12) := box27686_28_gram1903_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1903_run32_eq : (box27686_28_gram1903_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561758671762186b99675)) = box27686_28_gram1903_run32 := by decide +kernel

private theorem box27686_28_gram1903_run : box27686_28_gram1899_right.bind (run row27686Orientation.signs 42 0x826186b996b898b6967561758671762186b996756175762161a576a2a6219840615252a19571a27184a097402130827352738073975391439043954154314031327043a732a787a3a0739143a371537143717031) = box27686_28_gram1903_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6967561758671762186b996756175762161a576a2a6219840615252a19571a27184a097402130827352738073975391439043954154314031327043a732a787a3a0739143a371537143717031 box27686_28_gram1903_run0_eq (box27686_28_gram1903_run32_eq)

def box27686_28_gram1903 : Tree 12 := .close 42 0x826186b996b898b6967561758671762186b996756175762161a576a2a6219840615252a19571a27184a097402130827352738073975391439043954154314031327043a732a787a3a0739143a371537143717031
private theorem box27686_28_gram1903_checked : box27686_28_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1899_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1903_run (by decide +kernel)

def box27686_28_gram1899 : Tree 12 := .split 7 0xa05184a787a15471507375a1a471 3 7 (109169274574467) box27686_28_gram1900 box27686_28_gram1903
private theorem box27686_28_gram1899_checked : box27686_28_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1898_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1899_run box27686_28_gram1899_left_eq box27686_28_gram1899_right_eq box27686_28_gram1900_checked box27686_28_gram1903_checked

private def box27686_28_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1898_right.bind (run row27686Orientation.signs 10 0xa9749273507375a1a47184715471765197317031))).map Grid.toRows)
private def box27686_28_gram1904_run0 : Option (Grid 12) := box27686_28_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1904_run0_eq : (box27686_28_gram1898_right.bind (run row27686Orientation.signs 10 0xa9749273507375a1a47184715471765197317031)) = box27686_28_gram1904_run0 := by decide +kernel

private theorem box27686_28_gram1904_run : box27686_28_gram1898_right.bind (run row27686Orientation.signs 10 0xa9749273507375a1a47184715471765197317031) = box27686_28_gram1904_run0 :=
  box27686_28_gram1904_run0_eq

private def box27686_28_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1904_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1904_left : Option (Grid 12) := box27686_28_gram1904_leftRows.map Grid.ofRows
private theorem box27686_28_gram1904_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1904_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1904_left := by decide +kernel

private def box27686_28_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1904_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1904_right : Option (Grid 12) := box27686_28_gram1904_rightRows.map Grid.ofRows
private theorem box27686_28_gram1904_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1904_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1904_right := by decide +kernel

private def box27686_28_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1904_left.bind (run row27686Orientation.signs 32 0x108380a28162826186b996b898b6967561758671762182a098406175762184a021a77692615252a1a27140519541923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270))).map Grid.toRows)
private def box27686_28_gram1905_run0 : Option (Grid 12) := box27686_28_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1905_run0_eq : (box27686_28_gram1904_left.bind (run row27686Orientation.signs 32 0x108380a28162826186b996b898b6967561758671762182a098406175762184a021a77692615252a1a27140519541923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270)) = box27686_28_gram1905_run0 := by decide +kernel

private def box27686_28_gram1905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1905_run0.bind (run row27686Orientation.signs 13 0x108380a28162826186b996b898b6967561758671762182a09840))).map Grid.toRows)
private def box27686_28_gram1905_run32 : Option (Grid 12) := box27686_28_gram1905_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1905_run32_eq : (box27686_28_gram1905_run0.bind (run row27686Orientation.signs 13 0x108380a28162826186b996b898b6967561758671762182a09840)) = box27686_28_gram1905_run32 := by decide +kernel

private theorem box27686_28_gram1905_run : box27686_28_gram1904_left.bind (run row27686Orientation.signs 45 0x108380a28162826186b996b898b6967561758671762182a098406175762184a021a77692615252a1a27140519541923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270) = box27686_28_gram1905_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x108380a28162826186b996b898b6967561758671762182a098406175762184a021a77692615252a1a27140519541923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270 box27686_28_gram1905_run0_eq (box27686_28_gram1905_run32_eq)

def box27686_28_gram1905 : Tree 12 := .close 45 0x108380a28162826186b996b898b6967561758671762182a098406175762184a021a77692615252a1a27140519541923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270
private theorem box27686_28_gram1905_checked : box27686_28_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1904_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1905_run (by decide +kernel)

private def box27686_28_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1904_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270))).map Grid.toRows)
private def box27686_28_gram1906_run0 : Option (Grid 12) := box27686_28_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1906_run0_eq : (box27686_28_gram1904_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270)) = box27686_28_gram1906_run0 := by decide +kernel

private theorem box27686_28_gram1906_run : box27686_28_gram1904_right.bind (run row27686Orientation.signs 29 0x86b996b898b69675867176216175974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270) = box27686_28_gram1906_run0 :=
  box27686_28_gram1906_run0_eq

def box27686_28_gram1906 : Tree 12 := .close 29 0x86b996b898b69675867176216175974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270
private theorem box27686_28_gram1906_checked : box27686_28_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1904_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1906_run (by decide +kernel)

def box27686_28_gram1904 : Tree 12 := .split 10 0xa9749273507375a1a47184715471765197317031 3 7 (109169274574467) box27686_28_gram1905 box27686_28_gram1906
private theorem box27686_28_gram1904_checked : box27686_28_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1898_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1904_run box27686_28_gram1904_left_eq box27686_28_gram1904_right_eq box27686_28_gram1905_checked box27686_28_gram1906_checked

def box27686_28_gram1898 : Tree 12 := .split 2 0xa27354a1 1 7 (-39887057426491) box27686_28_gram1899 box27686_28_gram1904
theorem box27686_28_gram1898_checked : box27686_28_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1878_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1898_run box27686_28_gram1898_left_eq box27686_28_gram1898_right_eq box27686_28_gram1899_checked box27686_28_gram1904_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
