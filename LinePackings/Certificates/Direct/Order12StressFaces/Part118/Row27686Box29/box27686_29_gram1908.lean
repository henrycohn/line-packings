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
private def box27686_29_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1907_left.bind (run row27686Orientation.signs 3 0xa27375a1a371))).map Grid.toRows)
private def box27686_29_gram1908_run0 : Option (Grid 12) := box27686_29_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1908_run0_eq : (box27686_29_gram1907_left.bind (run row27686Orientation.signs 3 0xa27375a1a371)) = box27686_29_gram1908_run0 := by decide +kernel

private theorem box27686_29_gram1908_run : box27686_29_gram1907_left.bind (run row27686Orientation.signs 3 0xa27375a1a371) = box27686_29_gram1908_run0 :=
  box27686_29_gram1908_run0_eq

private def box27686_29_gram1908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1908_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram1908_left : Option (Grid 12) := box27686_29_gram1908_leftRows.map Grid.ofRows
private theorem box27686_29_gram1908_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1908_run0 0 0 3 7 (109482124463586) false = box27686_29_gram1908_left := by decide +kernel

private def box27686_29_gram1908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1908_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram1908_right : Option (Grid 12) := box27686_29_gram1908_rightRows.map Grid.ofRows
private theorem box27686_29_gram1908_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1908_run0 0 0 3 7 (109482124463586) true = box27686_29_gram1908_right := by decide +kernel

private def box27686_29_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1908_left.bind (run row27686Orientation.signs 14 0x80737653637287a1a27121a032702130a07376536372a37153717031))).map Grid.toRows)
private def box27686_29_gram1909_run0 : Option (Grid 12) := box27686_29_gram1909_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1909_run0_eq : (box27686_29_gram1908_left.bind (run row27686Orientation.signs 14 0x80737653637287a1a27121a032702130a07376536372a37153717031)) = box27686_29_gram1909_run0 := by decide +kernel

private theorem box27686_29_gram1909_run : box27686_29_gram1908_left.bind (run row27686Orientation.signs 14 0x80737653637287a1a27121a032702130a07376536372a37153717031) = box27686_29_gram1909_run0 :=
  box27686_29_gram1909_run0_eq

private def box27686_29_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1909_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1909_left : Option (Grid 12) := box27686_29_gram1909_leftRows.map Grid.ofRows
private theorem box27686_29_gram1909_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1909_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1909_left := by decide +kernel

private def box27686_29_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1909_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1909_right : Option (Grid 12) := box27686_29_gram1909_rightRows.map Grid.ofRows
private theorem box27686_29_gram1909_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1909_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1909_right := by decide +kernel

private def box27686_29_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1909_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a2715271854184a021a08490984076536372a08163715371a271403184a021a0849043a761a5a6758173a07380737653637287a175a154a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_29_gram1910_run0 : Option (Grid 12) := box27686_29_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1910_run0_eq : (box27686_29_gram1909_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a2715271854184a021a08490984076536372a08163715371a271403184a021a0849043a761a5a6758173a07380737653637287a175a154a1a081a471a371a27121a0)) = box27686_29_gram1910_run0 := by decide +kernel

private def box27686_29_gram1910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1910_run0.bind (run row27686Orientation.signs 23 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a271))).map Grid.toRows)
private def box27686_29_gram1910_run32 : Option (Grid 12) := box27686_29_gram1910_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1910_run32_eq : (box27686_29_gram1910_run0.bind (run row27686Orientation.signs 23 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a271)) = box27686_29_gram1910_run32 := by decide +kernel

private theorem box27686_29_gram1910_run : box27686_29_gram1909_left.bind (run row27686Orientation.signs 55 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a2715271854184a021a08490984076536372a08163715371a271403184a021a0849043a761a5a6758173a07380737653637287a175a154a1a081a471a371a27121a0) = box27686_29_gram1910_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a2715271854184a021a08490984076536372a08163715371a271403184a021a0849043a761a5a6758173a07380737653637287a175a154a1a081a471a371a27121a0 box27686_29_gram1910_run0_eq (box27686_29_gram1910_run32_eq)

def box27686_29_gram1910 : Tree 12 := .close 55 0x86b996b898b6967586759541762196b86175917486739173762121a09840978376536372615287a185a152a1a2715271854184a021a08490984076536372a08163715371a271403184a021a0849043a761a5a6758173a07380737653637287a175a154a1a081a471a371a27121a0
private theorem box27686_29_gram1910_checked : box27686_29_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1909_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1910_run (by decide +kernel)

private def box27686_29_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1909_right.bind (run row27686Orientation.signs 19 0x7653637252a121a09840a0815371a271403184a021a0849043a7a0737653637275a1a471a371))).map Grid.toRows)
private def box27686_29_gram1911_run0 : Option (Grid 12) := box27686_29_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1911_run0_eq : (box27686_29_gram1909_right.bind (run row27686Orientation.signs 19 0x7653637252a121a09840a0815371a271403184a021a0849043a7a0737653637275a1a471a371)) = box27686_29_gram1911_run0 := by decide +kernel

private theorem box27686_29_gram1911_run : box27686_29_gram1909_right.bind (run row27686Orientation.signs 19 0x7653637252a121a09840a0815371a271403184a021a0849043a7a0737653637275a1a471a371) = box27686_29_gram1911_run0 :=
  box27686_29_gram1911_run0_eq

private def box27686_29_gram1911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1911_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1911_left : Option (Grid 12) := box27686_29_gram1911_leftRows.map Grid.ofRows
private theorem box27686_29_gram1911_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1911_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram1911_left := by decide +kernel

private def box27686_29_gram1911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1911_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1911_right : Option (Grid 12) := box27686_29_gram1911_rightRows.map Grid.ofRows
private theorem box27686_29_gram1911_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1911_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram1911_right := by decide +kernel

private def box27686_29_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1911_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a19541762184a021a096b86175819386738573a073807398439143635261527632a47184715471a371637153714371a2715271327187317031))).map Grid.toRows)
private def box27686_29_gram1912_run0 : Option (Grid 12) := box27686_29_gram1912_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1912_run0_eq : (box27686_29_gram1911_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a19541762184a021a096b86175819386738573a073807398439143635261527632a47184715471a371637153714371a2715271327187317031)) = box27686_29_gram1912_run0 := by decide +kernel

private def box27686_29_gram1912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1912_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783))).map Grid.toRows)
private def box27686_29_gram1912_run32 : Option (Grid 12) := box27686_29_gram1912_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1912_run32_eq : (box27686_29_gram1912_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783)) = box27686_29_gram1912_run32 := by decide +kernel

private theorem box27686_29_gram1912_run : box27686_29_gram1911_left.bind (run row27686Orientation.signs 36 0x98b69675867597839753984387a185a19541762184a021a096b86175819386738573a073807398439143635261527632a47184715471a371637153714371a2715271327187317031) = box27686_29_gram1912_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675867597839753984387a185a19541762184a021a096b86175819386738573a073807398439143635261527632a47184715471a371637153714371a2715271327187317031 box27686_29_gram1912_run0_eq (box27686_29_gram1912_run32_eq)

def box27686_29_gram1912 : Tree 12 := .close 36 0x98b69675867597839753984387a185a19541762184a021a096b86175819386738573a073807398439143635261527632a47184715471a371637153714371a2715271327187317031
private theorem box27686_29_gram1912_checked : box27686_29_gram1912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1911_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1912_run (by decide +kernel)

private def box27686_29_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1911_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a152a163715371527195414031762184a021a03270a94043a742a7a6756175a9838173a073807391439043a0726072615275a154a1a471a3714371a27152717031))).map Grid.toRows)
private def box27686_29_gram1913_run0 : Option (Grid 12) := box27686_29_gram1913_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1913_run0_eq : (box27686_29_gram1911_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a152a163715371527195414031762184a021a03270a94043a742a7a6756175a9838173a073807391439043a0726072615275a154a1a471a3714371a27152717031)) = box27686_29_gram1913_run0 := by decide +kernel

private def box27686_29_gram1913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1913_run0.bind (run row27686Orientation.signs 20 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a1))).map Grid.toRows)
private def box27686_29_gram1913_run32 : Option (Grid 12) := box27686_29_gram1913_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1913_run32_eq : (box27686_29_gram1913_run0.bind (run row27686Orientation.signs 20 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a1)) = box27686_29_gram1913_run32 := by decide +kernel

private theorem box27686_29_gram1913_run : box27686_29_gram1911_right.bind (run row27686Orientation.signs 52 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a152a163715371527195414031762184a021a03270a94043a742a7a6756175a9838173a073807391439043a0726072615275a154a1a471a3714371a27152717031) = box27686_29_gram1913_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a152a163715371527195414031762184a021a03270a94043a742a7a6756175a9838173a073807391439043a0726072615275a154a1a471a3714371a27152717031 box27686_29_gram1913_run0_eq (box27686_29_gram1913_run32_eq)

def box27686_29_gram1913 : Tree 12 := .close 52 0x64a06490a6809680648086b960a996b8967584939783867380739753a653984390436472635287a152a163715371527195414031762184a021a03270a94043a742a7a6756175a9838173a073807391439043a0726072615275a154a1a471a3714371a27152717031
private theorem box27686_29_gram1913_checked : box27686_29_gram1913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1911_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1913_run (by decide +kernel)

def box27686_29_gram1911 : Tree 12 := .split 19 0x7653637252a121a09840a0815371a271403184a021a0849043a7a0737653637275a1a471a371 1 7 (-45873244227345) box27686_29_gram1912 box27686_29_gram1913
private theorem box27686_29_gram1911_checked : box27686_29_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1909_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1911_run box27686_29_gram1911_left_eq box27686_29_gram1911_right_eq box27686_29_gram1912_checked box27686_29_gram1913_checked

def box27686_29_gram1909 : Tree 12 := .split 14 0x80737653637287a1a27121a032702130a07376536372a37153717031 1 10 (91202914284630) box27686_29_gram1910 box27686_29_gram1911
private theorem box27686_29_gram1909_checked : box27686_29_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1908_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1909_run box27686_29_gram1909_left_eq box27686_29_gram1909_right_eq box27686_29_gram1910_checked box27686_29_gram1911_checked

private def box27686_29_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1908_right.bind (run row27686Orientation.signs 23 0xa27184a021a0849091738173a081a2719830213080737653637287a140313270a073a37153714371327187317031))).map Grid.toRows)
private def box27686_29_gram1914_run0 : Option (Grid 12) := box27686_29_gram1914_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1914_run0_eq : (box27686_29_gram1908_right.bind (run row27686Orientation.signs 23 0xa27184a021a0849091738173a081a2719830213080737653637287a140313270a073a37153714371327187317031)) = box27686_29_gram1914_run0 := by decide +kernel

private theorem box27686_29_gram1914_run : box27686_29_gram1908_right.bind (run row27686Orientation.signs 23 0xa27184a021a0849091738173a081a2719830213080737653637287a140313270a073a37153714371327187317031) = box27686_29_gram1914_run0 :=
  box27686_29_gram1914_run0_eq

private def box27686_29_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1914_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1914_left : Option (Grid 12) := box27686_29_gram1914_leftRows.map Grid.ofRows
private theorem box27686_29_gram1914_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1914_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1914_left := by decide +kernel

private def box27686_29_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1914_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1914_right : Option (Grid 12) := box27686_29_gram1914_rightRows.map Grid.ofRows
private theorem box27686_29_gram1914_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1914_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1914_right := by decide +kernel

private def box27686_29_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1914_left.bind (run row27686Orientation.signs 32 0x856285a152a186715271826186b996b89675867561759783867382738173975387a185a195716371537195418541762121a08490984061a5a6759783918390838173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_29_gram1915_run0 : Option (Grid 12) := box27686_29_gram1915_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1915_run0_eq : (box27686_29_gram1914_left.bind (run row27686Orientation.signs 32 0x856285a152a186715271826186b996b89675867561759783867382738173975387a185a195716371537195418541762121a08490984061a5a6759783918390838173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0)) = box27686_29_gram1915_run0 := by decide +kernel

private def box27686_29_gram1915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1915_run0.bind (run row27686Orientation.signs 16 0x856285a152a186715271826186b996b896758675617597838673827381739753))).map Grid.toRows)
private def box27686_29_gram1915_run32 : Option (Grid 12) := box27686_29_gram1915_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1915_run32_eq : (box27686_29_gram1915_run0.bind (run row27686Orientation.signs 16 0x856285a152a186715271826186b996b896758675617597838673827381739753)) = box27686_29_gram1915_run32 := by decide +kernel

private theorem box27686_29_gram1915_run : box27686_29_gram1914_left.bind (run row27686Orientation.signs 48 0x856285a152a186715271826186b996b89675867561759783867382738173975387a185a195716371537195418541762121a08490984061a5a6759783918390838173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0) = box27686_29_gram1915_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x856285a152a186715271826186b996b89675867561759783867382738173975387a185a195716371537195418541762121a08490984061a5a6759783918390838173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0 box27686_29_gram1915_run0_eq (box27686_29_gram1915_run32_eq)

def box27686_29_gram1915 : Tree 12 := .close 48 0x856285a152a186715271826186b996b89675867561759783867382738173975387a185a195716371537195418541762121a08490984061a5a6759783918390838173a073807376536372615287a175a184a154a152a1a081a471a371a27121a0
private theorem box27686_29_gram1915_checked : box27686_29_gram1915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1914_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1915_run (by decide +kernel)

private def box27686_29_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1914_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617585418621762121a0984097838273817380737653615287a185a152a15371a27152719541854184a021a0a07375a154a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1916_run0 : Option (Grid 12) := box27686_29_gram1916_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1916_run0_eq : (box27686_29_gram1914_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617585418621762121a0984097838273817380737653615287a185a152a15371a27152719541854184a021a0a07375a154a1a471a371a271)) = box27686_29_gram1916_run0 := by decide +kernel

private def box27686_29_gram1916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1916_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_29_gram1916_run32 : Option (Grid 12) := box27686_29_gram1916_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1916_run32_eq : (box27686_29_gram1916_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_29_gram1916_run32 := by decide +kernel

private theorem box27686_29_gram1916_run : box27686_29_gram1914_right.bind (run row27686Orientation.signs 33 0x826186b996b896758675617585418621762121a0984097838273817380737653615287a185a152a15371a27152719541854184a021a0a07375a154a1a471a371a271) = box27686_29_gram1916_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b896758675617585418621762121a0984097838273817380737653615287a185a152a15371a27152719541854184a021a0a07375a154a1a471a371a271 box27686_29_gram1916_run0_eq (box27686_29_gram1916_run32_eq)

def box27686_29_gram1916 : Tree 12 := .close 33 0x826186b996b896758675617585418621762121a0984097838273817380737653615287a185a152a15371a27152719541854184a021a0a07375a154a1a471a371a271
private theorem box27686_29_gram1916_checked : box27686_29_gram1916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1914_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1916_run (by decide +kernel)

def box27686_29_gram1914 : Tree 12 := .split 23 0xa27184a021a0849091738173a081a2719830213080737653637287a140313270a073a37153714371327187317031 1 10 (91202914284630) box27686_29_gram1915 box27686_29_gram1916
private theorem box27686_29_gram1914_checked : box27686_29_gram1914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1908_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1914_run box27686_29_gram1914_left_eq box27686_29_gram1914_right_eq box27686_29_gram1915_checked box27686_29_gram1916_checked

def box27686_29_gram1908 : Tree 12 := .split 3 0xa27375a1a371 3 7 (109482124463586) box27686_29_gram1909 box27686_29_gram1914
theorem box27686_29_gram1908_checked : box27686_29_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1907_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1908_run box27686_29_gram1908_left_eq box27686_29_gram1908_right_eq box27686_29_gram1909_checked box27686_29_gram1914_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
