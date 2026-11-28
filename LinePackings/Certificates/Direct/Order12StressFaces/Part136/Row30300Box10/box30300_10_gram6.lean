module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram5_left.bind (run row30300Orientation.signs 3 0x965121949154))).map Grid.toRows)
private def box30300_10_gram6_run0 : Option (Grid 12) := box30300_10_gram6_run0Rows.map Grid.ofRows
private theorem box30300_10_gram6_run0_eq : (box30300_10_gram5_left.bind (run row30300Orientation.signs 3 0x965121949154)) = box30300_10_gram6_run0 := by decide +kernel

private theorem box30300_10_gram6_run : box30300_10_gram5_left.bind (run row30300Orientation.signs 3 0x965121949154) = box30300_10_gram6_run0 :=
  box30300_10_gram6_run0_eq

private def box30300_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram6_run0 0 0 5 6 (44918269715655) false).map Grid.toRows)
private def box30300_10_gram6_left : Option (Grid 12) := box30300_10_gram6_leftRows.map Grid.ofRows
private theorem box30300_10_gram6_left_eq : splitChild? row30300Orientation.signs box30300_10_gram6_run0 0 0 5 6 (44918269715655) false = box30300_10_gram6_left := by decide +kernel

private def box30300_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram6_run0 0 0 5 6 (44918269715655) true).map Grid.toRows)
private def box30300_10_gram6_right : Option (Grid 12) := box30300_10_gram6_rightRows.map Grid.ofRows
private theorem box30300_10_gram6_right_eq : splitChild? row30300Orientation.signs box30300_10_gram6_run0 0 0 5 6 (44918269715655) true = box30300_10_gram6_right := by decide +kernel

private def box30300_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram6_left.bind (run row30300Orientation.signs 32 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051829042865062805260329081ba6182903210a16531652194a654805253619051b198938653864286a6858265816521656194986485649654b063536250629651))).map Grid.toRows)
private def box30300_10_gram7_run0 : Option (Grid 12) := box30300_10_gram7_run0Rows.map Grid.ofRows
private theorem box30300_10_gram7_run0_eq : (box30300_10_gram6_left.bind (run row30300Orientation.signs 32 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051829042865062805260329081ba6182903210a16531652194a654805253619051b198938653864286a6858265816521656194986485649654b063536250629651)) = box30300_10_gram7_run0 := by decide +kernel

private def box30300_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram7_run0.bind (run row30300Orientation.signs 32 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051))).map Grid.toRows)
private def box30300_10_gram7_run32 : Option (Grid 12) := box30300_10_gram7_run32Rows.map Grid.ofRows
private theorem box30300_10_gram7_run32_eq : (box30300_10_gram7_run0.bind (run row30300Orientation.signs 32 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051)) = box30300_10_gram7_run32 := by decide +kernel

private def box30300_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram7_run32.bind (run row30300Orientation.signs 22 0x42868290b3a7a365536190513120826531652154856250628052504260325361405182903120321042868265))).map Grid.toRows)
private def box30300_10_gram7_run64 : Option (Grid 12) := box30300_10_gram7_run64Rows.map Grid.ofRows
private theorem box30300_10_gram7_run64_eq : (box30300_10_gram7_run32.bind (run row30300Orientation.signs 22 0x42868290b3a7a365536190513120826531652154856250628052504260325361405182903120321042868265)) = box30300_10_gram7_run64 := by decide +kernel

private theorem box30300_10_gram7_run : box30300_10_gram6_left.bind (run row30300Orientation.signs 86 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051829042865062805260329081ba6182903210a16531652194a654805253619051b198938653864286a6858265816521656194986485649654b063536250629651) = box30300_10_gram7_run64 :=
  run_from_eq row30300Orientation.signs 32 54 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051829042865062805260329081ba6182903210a16531652194a654805253619051b198938653864286a6858265816521656194986485649654b063536250629651 box30300_10_gram7_run0_eq (run_from_eq row30300Orientation.signs 32 22 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051 box30300_10_gram7_run32_eq (box30300_10_gram7_run64_eq))

private def box30300_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram7_run64 0 0 4 5 (80514211819335) false).map Grid.toRows)
private def box30300_10_gram7_left : Option (Grid 12) := box30300_10_gram7_leftRows.map Grid.ofRows
private theorem box30300_10_gram7_left_eq : splitChild? row30300Orientation.signs box30300_10_gram7_run64 0 0 4 5 (80514211819335) false = box30300_10_gram7_left := by decide +kernel

private def box30300_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram7_run64 0 0 4 5 (80514211819335) true).map Grid.toRows)
private def box30300_10_gram7_right : Option (Grid 12) := box30300_10_gram7_rightRows.map Grid.ofRows
private theorem box30300_10_gram7_right_eq : splitChild? row30300Orientation.signs box30300_10_gram7_run64 0 0 4 5 (80514211819335) true = box30300_10_gram7_right := by decide +kernel

private def box30300_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram7_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198819461949864a654965491542154))).map Grid.toRows)
private def box30300_10_gram8_run0 : Option (Grid 12) := box30300_10_gram8_run0Rows.map Grid.ofRows
private theorem box30300_10_gram8_run0_eq : (box30300_10_gram7_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198819461949864a654965491542154)) = box30300_10_gram8_run0 := by decide +kernel

private theorem box30300_10_gram8_run : box30300_10_gram7_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198819461949864a654965491542154) = box30300_10_gram8_run0 :=
  box30300_10_gram8_run0_eq

def box30300_10_gram8 : Tree 12 := .close 13 0xa3b7ba61b361a3613120b198819461949864a654965491542154
private theorem box30300_10_gram8_checked : box30300_10_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram8_run (by decide +kernel)

private def box30300_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram7_right.bind (run row30300Orientation.signs 32 0xb362b2303210b098b3a7a365316561949864965421548093ba73b26393426532ba61b361a36193615361905131203210b19893b642868265a16531658194619498648564965492549154215450625042603240513210))).map Grid.toRows)
private def box30300_10_gram9_run0 : Option (Grid 12) := box30300_10_gram9_run0Rows.map Grid.ofRows
private theorem box30300_10_gram9_run0_eq : (box30300_10_gram7_right.bind (run row30300Orientation.signs 32 0xb362b2303210b098b3a7a365316561949864965421548093ba73b26393426532ba61b361a36193615361905131203210b19893b642868265a16531658194619498648564965492549154215450625042603240513210)) = box30300_10_gram9_run0 := by decide +kernel

private def box30300_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram9_run0.bind (run row30300Orientation.signs 11 0xb362b2303210b098b3a7a36531656194986496542154))).map Grid.toRows)
private def box30300_10_gram9_run32 : Option (Grid 12) := box30300_10_gram9_run32Rows.map Grid.ofRows
private theorem box30300_10_gram9_run32_eq : (box30300_10_gram9_run0.bind (run row30300Orientation.signs 11 0xb362b2303210b098b3a7a36531656194986496542154)) = box30300_10_gram9_run32 := by decide +kernel

private theorem box30300_10_gram9_run : box30300_10_gram7_right.bind (run row30300Orientation.signs 43 0xb362b2303210b098b3a7a365316561949864965421548093ba73b26393426532ba61b361a36193615361905131203210b19893b642868265a16531658194619498648564965492549154215450625042603240513210) = box30300_10_gram9_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0xb362b2303210b098b3a7a365316561949864965421548093ba73b26393426532ba61b361a36193615361905131203210b19893b642868265a16531658194619498648564965492549154215450625042603240513210 box30300_10_gram9_run0_eq (box30300_10_gram9_run32_eq)

def box30300_10_gram9 : Tree 12 := .close 43 0xb362b2303210b098b3a7a365316561949864965421548093ba73b26393426532ba61b361a36193615361905131203210b19893b642868265a16531658194619498648564965492549154215450625042603240513210
private theorem box30300_10_gram9_checked : box30300_10_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram9_run (by decide +kernel)

def box30300_10_gram7 : Tree 12 := .split 86 0x42868290b3a7a36553619051312082653165215485625062805250426032536140518290312032104286826531652154856250626032536190518290312032104286215480525061905182904286219450626032506190518290321042863165219450429081536190514051829042865062805260329081ba6182903210a16531652194a654805253619051b198938653864286a6858265816521656194986485649654b063536250629651 4 5 (80514211819335) box30300_10_gram8 box30300_10_gram9
private theorem box30300_10_gram7_checked : box30300_10_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram7_run box30300_10_gram7_left_eq box30300_10_gram7_right_eq box30300_10_gram8_checked box30300_10_gram9_checked

private def box30300_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram6_right.bind (run row30300Orientation.signs 12 0x53613165a964a654b561b1985386a6858165856496546154))).map Grid.toRows)
private def box30300_10_gram10_run0 : Option (Grid 12) := box30300_10_gram10_run0Rows.map Grid.ofRows
private theorem box30300_10_gram10_run0_eq : (box30300_10_gram6_right.bind (run row30300Orientation.signs 12 0x53613165a964a654b561b1985386a6858165856496546154)) = box30300_10_gram10_run0 := by decide +kernel

private theorem box30300_10_gram10_run : box30300_10_gram6_right.bind (run row30300Orientation.signs 12 0x53613165a964a654b561b1985386a6858165856496546154) = box30300_10_gram10_run0 :=
  box30300_10_gram10_run0_eq

private def box30300_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram10_run0 0 0 4 5 (80514211819335) false).map Grid.toRows)
private def box30300_10_gram10_left : Option (Grid 12) := box30300_10_gram10_leftRows.map Grid.ofRows
private theorem box30300_10_gram10_left_eq : splitChild? row30300Orientation.signs box30300_10_gram10_run0 0 0 4 5 (80514211819335) false = box30300_10_gram10_left := by decide +kernel

private def box30300_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram10_run0 0 0 4 5 (80514211819335) true).map Grid.toRows)
private def box30300_10_gram10_right : Option (Grid 12) := box30300_10_gram10_rightRows.map Grid.ofRows
private theorem box30300_10_gram10_right_eq : splitChild? row30300Orientation.signs box30300_10_gram10_run0 0 0 4 5 (80514211819335) true = box30300_10_gram10_right := by decide +kernel

private def box30300_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram10_left.bind (run row30300Orientation.signs 32 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b853a8a3b7b3a7a365b163ba61b36153613120b198b3a7a36531652165816481542154ba61536153a8b198a365a165816531656194219498648564a65496549154))).map Grid.toRows)
private def box30300_10_gram11_run0 : Option (Grid 12) := box30300_10_gram11_run0Rows.map Grid.ofRows
private theorem box30300_10_gram11_run0_eq : (box30300_10_gram10_left.bind (run row30300Orientation.signs 32 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b853a8a3b7b3a7a365b163ba61b36153613120b198b3a7a36531652165816481542154ba61536153a8b198a365a165816531656194219498648564a65496549154)) = box30300_10_gram11_run0 := by decide +kernel

private def box30300_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram11_run0.bind (run row30300Orientation.signs 25 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b8))).map Grid.toRows)
private def box30300_10_gram11_run32 : Option (Grid 12) := box30300_10_gram11_run32Rows.map Grid.ofRows
private theorem box30300_10_gram11_run32_eq : (box30300_10_gram11_run0.bind (run row30300Orientation.signs 25 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b8)) = box30300_10_gram11_run32 := by decide +kernel

private theorem box30300_10_gram11_run : box30300_10_gram10_left.bind (run row30300Orientation.signs 57 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b853a8a3b7b3a7a365b163ba61b36153613120b198b3a7a36531652165816481542154ba61536153a8b198a365a165816531656194219498648564a65496549154) = box30300_10_gram11_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b853a8a3b7b3a7a365b163ba61b36153613120b198b3a7a36531652165816481542154ba61536153a8b198a365a165816531656194219498648564a65496549154 box30300_10_gram11_run0_eq (box30300_10_gram11_run32_eq)

def box30300_10_gram11 : Tree 12 := .close 57 0x41b991b6b496b196b495619496b3b593b563b16363b19361536153a86398a3b7b3a793b631b6a365ba73b163ba61b36193b853a8a3b7b3a7a365b163ba61b36153613120b198b3a7a36531652165816481542154ba61536153a8b198a365a165816531656194219498648564a65496549154
private theorem box30300_10_gram11_checked : box30300_10_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram11_run (by decide +kernel)

private def box30300_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram10_right.bind (run row30300Orientation.signs 32 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61b361a36150613165b16353a8b198b3a7816481546032ba61a361536131203210b598b198b496a195a6858165316521658194619498648564a954965491542154))).map Grid.toRows)
private def box30300_10_gram12_run0 : Option (Grid 12) := box30300_10_gram12_run0Rows.map Grid.ofRows
private theorem box30300_10_gram12_run0_eq : (box30300_10_gram10_right.bind (run row30300Orientation.signs 32 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61b361a36150613165b16353a8b198b3a7816481546032ba61a361536131203210b598b198b496a195a6858165316521658194619498648564a954965491542154)) = box30300_10_gram12_run0 := by decide +kernel

private def box30300_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram12_run0.bind (run row30300Orientation.signs 32 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61))).map Grid.toRows)
private def box30300_10_gram12_run32 : Option (Grid 12) := box30300_10_gram12_run32Rows.map Grid.ofRows
private theorem box30300_10_gram12_run32_eq : (box30300_10_gram12_run0.bind (run row30300Orientation.signs 32 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61)) = box30300_10_gram12_run32 := by decide +kernel

private def box30300_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram12_run32.bind (run row30300Orientation.signs 25 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b3619051))).map Grid.toRows)
private def box30300_10_gram12_run64 : Option (Grid 12) := box30300_10_gram12_run64Rows.map Grid.ofRows
private theorem box30300_10_gram12_run64_eq : (box30300_10_gram12_run32.bind (run row30300Orientation.signs 25 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b3619051)) = box30300_10_gram12_run64 := by decide +kernel

private theorem box30300_10_gram12_run : box30300_10_gram10_right.bind (run row30300Orientation.signs 89 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61b361a36150613165b16353a8b198b3a7816481546032ba61a361536131203210b598b198b496a195a6858165316521658194619498648564a954965491542154) = box30300_10_gram12_run64 :=
  run_from_eq row30300Orientation.signs 32 57 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61b361a36150613165b16353a8b198b3a7816481546032ba61a361536131203210b598b198b496a195a6858165316521658194619498648564a954965491542154 box30300_10_gram12_run0_eq (run_from_eq row30300Orientation.signs 32 25 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61 box30300_10_gram12_run32_eq (box30300_10_gram12_run64_eq))

private def box30300_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram12_run64 0 0 5 6 (55174545141358) false).map Grid.toRows)
private def box30300_10_gram12_left : Option (Grid 12) := box30300_10_gram12_leftRows.map Grid.ofRows
private theorem box30300_10_gram12_left_eq : splitChild? row30300Orientation.signs box30300_10_gram12_run64 0 0 5 6 (55174545141358) false = box30300_10_gram12_left := by decide +kernel

private def box30300_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram12_run64 0 0 5 6 (55174545141358) true).map Grid.toRows)
private def box30300_10_gram12_right : Option (Grid 12) := box30300_10_gram12_rightRows.map Grid.ofRows
private theorem box30300_10_gram12_right_eq : splitChild? row30300Orientation.signs box30300_10_gram12_run64 0 0 5 6 (55174545141358) true = box30300_10_gram12_right := by decide +kernel

private def box30300_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram12_left.bind (run row30300Orientation.signs 22 0xb3616351312053a8a3b7b3a731b6ba95b195a365216561948564a654965496b3b563ba71b361936153617130))).map Grid.toRows)
private def box30300_10_gram13_run0 : Option (Grid 12) := box30300_10_gram13_run0Rows.map Grid.ofRows
private theorem box30300_10_gram13_run0_eq : (box30300_10_gram12_left.bind (run row30300Orientation.signs 22 0xb3616351312053a8a3b7b3a731b6ba95b195a365216561948564a654965496b3b563ba71b361936153617130)) = box30300_10_gram13_run0 := by decide +kernel

private theorem box30300_10_gram13_run : box30300_10_gram12_left.bind (run row30300Orientation.signs 22 0xb3616351312053a8a3b7b3a731b6ba95b195a365216561948564a654965496b3b563ba71b361936153617130) = box30300_10_gram13_run0 :=
  box30300_10_gram13_run0_eq

def box30300_10_gram13 : Tree 12 := .close 22 0xb3616351312053a8a3b7b3a731b6ba95b195a365216561948564a654965496b3b563ba71b361936153617130
private theorem box30300_10_gram13_checked : box30300_10_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram13_run (by decide +kernel)

private def box30300_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram12_right.bind (run row30300Orientation.signs 15 0x916561949184986496b3819393613120b3a793b6a3652165619498649654))).map Grid.toRows)
private def box30300_10_gram14_run0 : Option (Grid 12) := box30300_10_gram14_run0Rows.map Grid.ofRows
private theorem box30300_10_gram14_run0_eq : (box30300_10_gram12_right.bind (run row30300Orientation.signs 15 0x916561949184986496b3819393613120b3a793b6a3652165619498649654)) = box30300_10_gram14_run0 := by decide +kernel

private theorem box30300_10_gram14_run : box30300_10_gram12_right.bind (run row30300Orientation.signs 15 0x916561949184986496b3819393613120b3a793b6a3652165619498649654) = box30300_10_gram14_run0 :=
  box30300_10_gram14_run0_eq

def box30300_10_gram14 : Tree 12 := .close 15 0x916561949184986496b3819393613120b3a793b6a3652165619498649654
private theorem box30300_10_gram14_checked : box30300_10_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram14_run (by decide +kernel)

def box30300_10_gram12 : Tree 12 := .split 89 0x53a8a3b7b3a73165b19470b3b163ba61b361a36153a8b098a3b7b3a7b495b4653165b1948093b563b163b063ba61b361905153a8a3b7b3a793b6b465b563b16350626032ba61b361a361936153613210b3a73165b16353a8a3b7b3a7ba61b361ba73b16393b8b3a7ba73ba61b163b3a7ba61b361a36150613165b16353a8b198b3a7816481546032ba61a361536131203210b598b198b496a195a6858165316521658194619498648564a954965491542154 5 6 (55174545141358) box30300_10_gram13 box30300_10_gram14
private theorem box30300_10_gram12_checked : box30300_10_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram12_run box30300_10_gram12_left_eq box30300_10_gram12_right_eq box30300_10_gram13_checked box30300_10_gram14_checked

def box30300_10_gram10 : Tree 12 := .split 12 0x53613165a964a654b561b1985386a6858165856496546154 4 5 (80514211819335) box30300_10_gram11 box30300_10_gram12
private theorem box30300_10_gram10_checked : box30300_10_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram10_run box30300_10_gram10_left_eq box30300_10_gram10_right_eq box30300_10_gram11_checked box30300_10_gram12_checked

def box30300_10_gram6 : Tree 12 := .split 3 0x965121949154 5 6 (44918269715655) box30300_10_gram7 box30300_10_gram10
theorem box30300_10_gram6_checked : box30300_10_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram6_run box30300_10_gram6_left_eq box30300_10_gram6_right_eq box30300_10_gram7_checked box30300_10_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
