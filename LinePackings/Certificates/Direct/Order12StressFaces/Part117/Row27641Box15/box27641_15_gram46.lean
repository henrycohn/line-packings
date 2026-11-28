module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1))).map Grid.toRows)
private def box27641_15_gram46_run0 : Option (Grid 12) := box27641_15_gram46_run0Rows.map Grid.ofRows
private theorem box27641_15_gram46_run0_eq : (box27641_15_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1)) = box27641_15_gram46_run0 := by decide +kernel

private theorem box27641_15_gram46_run : box27641_15_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1) = box27641_15_gram46_run0 :=
  box27641_15_gram46_run0_eq

private def box27641_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram46_run0 0 0 5 9 (-67409182540458) false).map Grid.toRows)
private def box27641_15_gram46_left : Option (Grid 12) := box27641_15_gram46_leftRows.map Grid.ofRows
private theorem box27641_15_gram46_left_eq : splitChild? row27641Orientation.signs box27641_15_gram46_run0 0 0 5 9 (-67409182540458) false = box27641_15_gram46_left := by decide +kernel

private def box27641_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram46_run0 0 0 5 9 (-67409182540458) true).map Grid.toRows)
private def box27641_15_gram46_right : Option (Grid 12) := box27641_15_gram46_rightRows.map Grid.ofRows
private theorem box27641_15_gram46_right_eq : splitChild? row27641Orientation.signs box27641_15_gram46_run0 0 0 5 9 (-67409182540458) true = box27641_15_gram46_right := by decide +kernel

private def box27641_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram46_left.bind (run row27641Orientation.signs 12 0x739897a8a89797a871a5a84175a9b195a195619481939153))).map Grid.toRows)
private def box27641_15_gram47_run0 : Option (Grid 12) := box27641_15_gram47_run0Rows.map Grid.ofRows
private theorem box27641_15_gram47_run0_eq : (box27641_15_gram46_left.bind (run row27641Orientation.signs 12 0x739897a8a89797a871a5a84175a9b195a195619481939153)) = box27641_15_gram47_run0 := by decide +kernel

private theorem box27641_15_gram47_run : box27641_15_gram46_left.bind (run row27641Orientation.signs 12 0x739897a8a89797a871a5a84175a9b195a195619481939153) = box27641_15_gram47_run0 :=
  box27641_15_gram47_run0_eq

private def box27641_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram47_run0 0 0 1 9 (150855610753380) false).map Grid.toRows)
private def box27641_15_gram47_left : Option (Grid 12) := box27641_15_gram47_leftRows.map Grid.ofRows
private theorem box27641_15_gram47_left_eq : splitChild? row27641Orientation.signs box27641_15_gram47_run0 0 0 1 9 (150855610753380) false = box27641_15_gram47_left := by decide +kernel

private def box27641_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram47_run0 0 0 1 9 (150855610753380) true).map Grid.toRows)
private def box27641_15_gram47_right : Option (Grid 12) := box27641_15_gram47_rightRows.map Grid.ofRows
private theorem box27641_15_gram47_right_eq : splitChild? row27641Orientation.signs box27641_15_gram47_run0 0 0 1 9 (150855610753380) true = box27641_15_gram47_right := by decide +kernel

private def box27641_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram47_left.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a973a971a997a8a3987398a897a98760948493719397814381a051a841a34140316021216071bab7a997a8a897ba956094849381937193549143915091a9419031))).map Grid.toRows)
private def box27641_15_gram48_run0 : Option (Grid 12) := box27641_15_gram48_run0Rows.map Grid.ofRows
private theorem box27641_15_gram48_run0_eq : (box27641_15_gram47_left.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a973a971a997a8a3987398a897a98760948493719397814381a051a841a34140316021216071bab7a997a8a897ba956094849381937193549143915091a9419031)) = box27641_15_gram48_run0 := by decide +kernel

private def box27641_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram48_run0.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a9))).map Grid.toRows)
private def box27641_15_gram48_run32 : Option (Grid 12) := box27641_15_gram48_run32Rows.map Grid.ofRows
private theorem box27641_15_gram48_run32_eq : (box27641_15_gram48_run0.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a9)) = box27641_15_gram48_run32 := by decide +kernel

private def box27641_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram48_run32.bind (run row27641Orientation.signs 3 0x51a7a18771b6))).map Grid.toRows)
private def box27641_15_gram48_run64 : Option (Grid 12) := box27641_15_gram48_run64Rows.map Grid.ofRows
private theorem box27641_15_gram48_run64_eq : (box27641_15_gram48_run32.bind (run row27641Orientation.signs 3 0x51a7a18771b6)) = box27641_15_gram48_run64 := by decide +kernel

private theorem box27641_15_gram48_run : box27641_15_gram47_left.bind (run row27641Orientation.signs 67 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a973a971a997a8a3987398a897a98760948493719397814381a051a841a34140316021216071bab7a997a8a897ba956094849381937193549143915091a9419031) = box27641_15_gram48_run64 :=
  run_from_eq row27641Orientation.signs 32 35 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a973a971a997a8a3987398a897a98760948493719397814381a051a841a34140316021216071bab7a997a8a897ba956094849381937193549143915091a9419031 box27641_15_gram48_run0_eq (run_from_eq row27641Orientation.signs 32 3 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a9 box27641_15_gram48_run32_eq (box27641_15_gram48_run64_eq))

def box27641_15_gram48 : Tree 12 := .close 67 0x51a7a18771b6b795b175b7a397a375a3a8937193a973b76153415431762075a970a973a871a8a3987398a897a9876094719397837062a841a34140317621602121606120b7a973a971a997a8a3987398a897a98760948493719397814381a051a841a34140316021216071bab7a997a8a897ba956094849381937193549143915091a9419031
private theorem box27641_15_gram48_checked : box27641_15_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram48_run (by decide +kernel)

private def box27641_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram47_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_15_gram49_run0 : Option (Grid 12) := box27641_15_gram49_run0Rows.map Grid.ofRows
private theorem box27641_15_gram49_run0_eq : (box27641_15_gram47_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_15_gram49_run0 := by decide +kernel

private theorem box27641_15_gram49_run : box27641_15_gram47_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_15_gram49_run0 :=
  box27641_15_gram49_run0_eq

def box27641_15_gram49 : Tree 12 := .close 1 0x9051
private theorem box27641_15_gram49_checked : box27641_15_gram49.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram49_run (by decide +kernel)

def box27641_15_gram47 : Tree 12 := .split 12 0x739897a8a89797a871a5a84175a9b195a195619481939153 1 9 (150855610753380) box27641_15_gram48 box27641_15_gram49
private theorem box27641_15_gram47_checked : box27641_15_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram47_run box27641_15_gram47_left_eq box27641_15_gram47_right_eq box27641_15_gram48_checked box27641_15_gram49_checked

private theorem box27641_15_gram50_run : box27641_15_gram46_right.bind (run row27641Orientation.signs 0 0x0) = box27641_15_gram46_right :=
  run_from_zero row27641Orientation.signs 0 box27641_15_gram46_right

private def box27641_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram46_right 0 0 1 9 (165106428632195) false).map Grid.toRows)
private def box27641_15_gram50_left : Option (Grid 12) := box27641_15_gram50_leftRows.map Grid.ofRows
private theorem box27641_15_gram50_left_eq : splitChild? row27641Orientation.signs box27641_15_gram46_right 0 0 1 9 (165106428632195) false = box27641_15_gram50_left := by decide +kernel

private def box27641_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram46_right 0 0 1 9 (165106428632195) true).map Grid.toRows)
private def box27641_15_gram50_right : Option (Grid 12) := box27641_15_gram50_rightRows.map Grid.ofRows
private theorem box27641_15_gram50_right_eq : splitChild? row27641Orientation.signs box27641_15_gram46_right 0 0 1 9 (165106428632195) true = box27641_15_gram50_right := by decide +kernel

private def box27641_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram50_left.bind (run row27641Orientation.signs 12 0x602121606094403143816021216061946094819343919031))).map Grid.toRows)
private def box27641_15_gram51_run0 : Option (Grid 12) := box27641_15_gram51_run0Rows.map Grid.ofRows
private theorem box27641_15_gram51_run0_eq : (box27641_15_gram50_left.bind (run row27641Orientation.signs 12 0x602121606094403143816021216061946094819343919031)) = box27641_15_gram51_run0 := by decide +kernel

private theorem box27641_15_gram51_run : box27641_15_gram50_left.bind (run row27641Orientation.signs 12 0x602121606094403143816021216061946094819343919031) = box27641_15_gram51_run0 :=
  box27641_15_gram51_run0_eq

private def box27641_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram51_run0 0 0 5 9 (-48642777247030) false).map Grid.toRows)
private def box27641_15_gram51_left : Option (Grid 12) := box27641_15_gram51_leftRows.map Grid.ofRows
private theorem box27641_15_gram51_left_eq : splitChild? row27641Orientation.signs box27641_15_gram51_run0 0 0 5 9 (-48642777247030) false = box27641_15_gram51_left := by decide +kernel

private def box27641_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram51_run0 0 0 5 9 (-48642777247030) true).map Grid.toRows)
private def box27641_15_gram51_right : Option (Grid 12) := box27641_15_gram51_rightRows.map Grid.ofRows
private theorem box27641_15_gram51_right_eq : splitChild? row27641Orientation.signs box27641_15_gram51_run0 0 0 5 9 (-48642777247030) true = box27641_15_gram51_right := by decide +kernel

private def box27641_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram51_left.bind (run row27641Orientation.signs 16 0x7398a89797a8a897321097a871a5a051a84160212160b195a195509160212160))).map Grid.toRows)
private def box27641_15_gram52_run0 : Option (Grid 12) := box27641_15_gram52_run0Rows.map Grid.ofRows
private theorem box27641_15_gram52_run0_eq : (box27641_15_gram51_left.bind (run row27641Orientation.signs 16 0x7398a89797a8a897321097a871a5a051a84160212160b195a195509160212160)) = box27641_15_gram52_run0 := by decide +kernel

private theorem box27641_15_gram52_run : box27641_15_gram51_left.bind (run row27641Orientation.signs 16 0x7398a89797a8a897321097a871a5a051a84160212160b195a195509160212160) = box27641_15_gram52_run0 :=
  box27641_15_gram52_run0_eq

private def box27641_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram52_run0 0 0 1 9 (147253687338521) false).map Grid.toRows)
private def box27641_15_gram52_left : Option (Grid 12) := box27641_15_gram52_leftRows.map Grid.ofRows
private theorem box27641_15_gram52_left_eq : splitChild? row27641Orientation.signs box27641_15_gram52_run0 0 0 1 9 (147253687338521) false = box27641_15_gram52_left := by decide +kernel

private def box27641_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram52_run0 0 0 1 9 (147253687338521) true).map Grid.toRows)
private def box27641_15_gram52_right : Option (Grid 12) := box27641_15_gram52_rightRows.map Grid.ofRows
private theorem box27641_15_gram52_right_eq : splitChild? row27641Orientation.signs box27641_15_gram52_run0 0 0 1 9 (147253687338521) true = box27641_15_gram52_right := by decide +kernel

private def box27641_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram52_left.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5ba957395719365b186916391b2618641923121606120321075a997a8a9876094a841a34180314031602121609230612063946094849381934391a09180919031))).map Grid.toRows)
private def box27641_15_gram53_run0 : Option (Grid 12) := box27641_15_gram53_run0Rows.map Grid.ofRows
private theorem box27641_15_gram53_run0_eq : (box27641_15_gram52_left.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5ba957395719365b186916391b2618641923121606120321075a997a8a9876094a841a34180314031602121609230612063946094849381934391a09180919031)) = box27641_15_gram53_run0 := by decide +kernel

private def box27641_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram53_run0.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5))).map Grid.toRows)
private def box27641_15_gram53_run32 : Option (Grid 12) := box27641_15_gram53_run32Rows.map Grid.ofRows
private theorem box27641_15_gram53_run32_eq : (box27641_15_gram53_run0.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5)) = box27641_15_gram53_run32 := by decide +kernel

private def box27641_15_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram53_run32.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b2619261))).map Grid.toRows)
private def box27641_15_gram53_run64 : Option (Grid 12) := box27641_15_gram53_run64Rows.map Grid.ofRows
private theorem box27641_15_gram53_run64_eq : (box27641_15_gram53_run32.bind (run row27641Orientation.signs 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b2619261)) = box27641_15_gram53_run64 := by decide +kernel

private theorem box27641_15_gram53_run : box27641_15_gram52_left.bind (run row27641Orientation.signs 96 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5ba957395719365b186916391b2618641923121606120321075a997a8a9876094a841a34180314031602121609230612063946094849381934391a09180919031) = box27641_15_gram53_run64 :=
  run_from_eq row27641Orientation.signs 32 64 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5ba957395719365b186916391b2618641923121606120321075a997a8a9876094a841a34180314031602121609230612063946094849381934391a09180919031 box27641_15_gram53_run0_eq (run_from_eq row27641Orientation.signs 32 32 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5 box27641_15_gram53_run32_eq (box27641_15_gram53_run64_eq))

def box27641_15_gram53 : Tree 12 := .close 96 0xba53a3b253b2b3a253a2ba32a281b261826152613261a841a34121306120321086b952a9a39882a7a897a28752b6ba95a18465b3a2b3b2a39781b861b261926182613261963192316031862163212160a9406310321071bab7a997a882a7a897a287a087a2b371937062b261826176216021219097a8a3987398a89792b671a5ba957395719365b186916391b2618641923121606120321075a997a8a9876094a841a34180314031602121609230612063946094849381934391a09180919031
private theorem box27641_15_gram53_checked : box27641_15_gram53.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram53_run (by decide +kernel)

private def box27641_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram52_right.bind (run row27641Orientation.signs 32 0x8062603286b163b182b132b18271b26180616341602121306120321071bab8a9b7a997a8b798a987ba95609421b386b132b1b8914081b261a84180312180a940823086b9b195a195a09561948493819380938043439150919031))).map Grid.toRows)
private def box27641_15_gram54_run0 : Option (Grid 12) := box27641_15_gram54_run0Rows.map Grid.ofRows
private theorem box27641_15_gram54_run0_eq : (box27641_15_gram52_right.bind (run row27641Orientation.signs 32 0x8062603286b163b182b132b18271b26180616341602121306120321071bab8a9b7a997a8b798a987ba95609421b386b132b1b8914081b261a84180312180a940823086b9b195a195a09561948493819380938043439150919031)) = box27641_15_gram54_run0 := by decide +kernel

private def box27641_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram54_run0.bind (run row27641Orientation.signs 13 0x8062603286b163b182b132b18271b26180616341602121306120))).map Grid.toRows)
private def box27641_15_gram54_run32 : Option (Grid 12) := box27641_15_gram54_run32Rows.map Grid.ofRows
private theorem box27641_15_gram54_run32_eq : (box27641_15_gram54_run0.bind (run row27641Orientation.signs 13 0x8062603286b163b182b132b18271b26180616341602121306120)) = box27641_15_gram54_run32 := by decide +kernel

private theorem box27641_15_gram54_run : box27641_15_gram52_right.bind (run row27641Orientation.signs 45 0x8062603286b163b182b132b18271b26180616341602121306120321071bab8a9b7a997a8b798a987ba95609421b386b132b1b8914081b261a84180312180a940823086b9b195a195a09561948493819380938043439150919031) = box27641_15_gram54_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0x8062603286b163b182b132b18271b26180616341602121306120321071bab8a9b7a997a8b798a987ba95609421b386b132b1b8914081b261a84180312180a940823086b9b195a195a09561948493819380938043439150919031 box27641_15_gram54_run0_eq (box27641_15_gram54_run32_eq)

def box27641_15_gram54 : Tree 12 := .close 45 0x8062603286b163b182b132b18271b26180616341602121306120321071bab8a9b7a997a8b798a987ba95609421b386b132b1b8914081b261a84180312180a940823086b9b195a195a09561948493819380938043439150919031
private theorem box27641_15_gram54_checked : box27641_15_gram54.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram54_run (by decide +kernel)

def box27641_15_gram52 : Tree 12 := .split 16 0x7398a89797a8a897321097a871a5a051a84160212160b195a195509160212160 1 9 (147253687338521) box27641_15_gram53 box27641_15_gram54
private theorem box27641_15_gram52_checked : box27641_15_gram52.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram52_run box27641_15_gram52_left_eq box27641_15_gram52_right_eq box27641_15_gram53_checked box27641_15_gram54_checked

private def box27641_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram51_right.bind (run row27641Orientation.signs 4 0x3210b895b1958593))).map Grid.toRows)
private def box27641_15_gram55_run0 : Option (Grid 12) := box27641_15_gram55_run0Rows.map Grid.ofRows
private theorem box27641_15_gram55_run0_eq : (box27641_15_gram51_right.bind (run row27641Orientation.signs 4 0x3210b895b1958593)) = box27641_15_gram55_run0 := by decide +kernel

private theorem box27641_15_gram55_run : box27641_15_gram51_right.bind (run row27641Orientation.signs 4 0x3210b895b1958593) = box27641_15_gram55_run0 :=
  box27641_15_gram55_run0_eq

private def box27641_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram55_run0 0 0 1 9 (147253687338521) false).map Grid.toRows)
private def box27641_15_gram55_left : Option (Grid 12) := box27641_15_gram55_leftRows.map Grid.ofRows
private theorem box27641_15_gram55_left_eq : splitChild? row27641Orientation.signs box27641_15_gram55_run0 0 0 1 9 (147253687338521) false = box27641_15_gram55_left := by decide +kernel

private def box27641_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram55_run0 0 0 1 9 (147253687338521) true).map Grid.toRows)
private def box27641_15_gram55_right : Option (Grid 12) := box27641_15_gram55_rightRows.map Grid.ofRows
private theorem box27641_15_gram55_right_eq : splitChild? row27641Orientation.signs box27641_15_gram55_run0 0 0 1 9 (147253687338521) true = box27641_15_gram55_right := by decide +kernel

private def box27641_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram55_left.bind (run row27641Orientation.signs 31 0x10939061963163216021213061203210326160316321216063106021219092b66391b2619231216061203210609440316021216092306394609443919031))).map Grid.toRows)
private def box27641_15_gram56_run0 : Option (Grid 12) := box27641_15_gram56_run0Rows.map Grid.ofRows
private theorem box27641_15_gram56_run0_eq : (box27641_15_gram55_left.bind (run row27641Orientation.signs 31 0x10939061963163216021213061203210326160316321216063106021219092b66391b2619231216061203210609440316021216092306394609443919031)) = box27641_15_gram56_run0 := by decide +kernel

private theorem box27641_15_gram56_run : box27641_15_gram55_left.bind (run row27641Orientation.signs 31 0x10939061963163216021213061203210326160316321216063106021219092b66391b2619231216061203210609440316021216092306394609443919031) = box27641_15_gram56_run0 :=
  box27641_15_gram56_run0_eq

def box27641_15_gram56 : Tree 12 := .close 31 0x10939061963163216021213061203210326160316321216063106021219092b66391b2619231216061203210609440316021216092306394609443919031
private theorem box27641_15_gram56_checked : box27641_15_gram56.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram56_run (by decide +kernel)

private def box27641_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram55_right.bind (run row27641Orientation.signs 32 0xa287a295926452b34281b26182615261a841923184902180823061203210a987609465b14081a841803121809230823086b9b195a195849381938093804396b143919031))).map Grid.toRows)
private def box27641_15_gram57_run0 : Option (Grid 12) := box27641_15_gram57_run0Rows.map Grid.ofRows
private theorem box27641_15_gram57_run0_eq : (box27641_15_gram55_right.bind (run row27641Orientation.signs 32 0xa287a295926452b34281b26182615261a841923184902180823061203210a987609465b14081a841803121809230823086b9b195a195849381938093804396b143919031)) = box27641_15_gram57_run0 := by decide +kernel

private def box27641_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram57_run0.bind (run row27641Orientation.signs 2 0xa287a295))).map Grid.toRows)
private def box27641_15_gram57_run32 : Option (Grid 12) := box27641_15_gram57_run32Rows.map Grid.ofRows
private theorem box27641_15_gram57_run32_eq : (box27641_15_gram57_run0.bind (run row27641Orientation.signs 2 0xa287a295)) = box27641_15_gram57_run32 := by decide +kernel

private theorem box27641_15_gram57_run : box27641_15_gram55_right.bind (run row27641Orientation.signs 34 0xa287a295926452b34281b26182615261a841923184902180823061203210a987609465b14081a841803121809230823086b9b195a195849381938093804396b143919031) = box27641_15_gram57_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0xa287a295926452b34281b26182615261a841923184902180823061203210a987609465b14081a841803121809230823086b9b195a195849381938093804396b143919031 box27641_15_gram57_run0_eq (box27641_15_gram57_run32_eq)

def box27641_15_gram57 : Tree 12 := .close 34 0xa287a295926452b34281b26182615261a841923184902180823061203210a987609465b14081a841803121809230823086b9b195a195849381938093804396b143919031
private theorem box27641_15_gram57_checked : box27641_15_gram57.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram57_run (by decide +kernel)

def box27641_15_gram55 : Tree 12 := .split 4 0x3210b895b1958593 1 9 (147253687338521) box27641_15_gram56 box27641_15_gram57
private theorem box27641_15_gram55_checked : box27641_15_gram55.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram55_run box27641_15_gram55_left_eq box27641_15_gram55_right_eq box27641_15_gram56_checked box27641_15_gram57_checked

def box27641_15_gram51 : Tree 12 := .split 12 0x602121606094403143816021216061946094819343919031 5 9 (-48642777247030) box27641_15_gram52 box27641_15_gram55
private theorem box27641_15_gram51_checked : box27641_15_gram51.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram51_run box27641_15_gram51_left_eq box27641_15_gram51_right_eq box27641_15_gram52_checked box27641_15_gram55_checked

private def box27641_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram50_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_15_gram58_run0 : Option (Grid 12) := box27641_15_gram58_run0Rows.map Grid.ofRows
private theorem box27641_15_gram58_run0_eq : (box27641_15_gram50_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_15_gram58_run0 := by decide +kernel

private theorem box27641_15_gram58_run : box27641_15_gram50_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_15_gram58_run0 :=
  box27641_15_gram58_run0_eq

def box27641_15_gram58 : Tree 12 := .close 1 0x9051
private theorem box27641_15_gram58_checked : box27641_15_gram58.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram58_run (by decide +kernel)

def box27641_15_gram50 : Tree 12 := .split 0 0x0 1 9 (165106428632195) box27641_15_gram51 box27641_15_gram58
private theorem box27641_15_gram50_checked : box27641_15_gram50.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram50_run box27641_15_gram50_left_eq box27641_15_gram50_right_eq box27641_15_gram51_checked box27641_15_gram58_checked

def box27641_15_gram46 : Tree 12 := .split 2 0x853196b1 5 9 (-67409182540458) box27641_15_gram47 box27641_15_gram50
theorem box27641_15_gram46_checked : box27641_15_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram46_run box27641_15_gram46_left_eq box27641_15_gram46_right_eq box27641_15_gram47_checked box27641_15_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
