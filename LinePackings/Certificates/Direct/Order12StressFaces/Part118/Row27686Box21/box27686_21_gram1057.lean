module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1041_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_21_gram1057_run0 : Option (Grid 12) := box27686_21_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1057_run0_eq : (box27686_21_gram1041_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_21_gram1057_run0 := by decide +kernel

private theorem box27686_21_gram1057_run : box27686_21_gram1041_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_21_gram1057_run0 :=
  box27686_21_gram1057_run0_eq

private def box27686_21_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1057_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1057_left : Option (Grid 12) := box27686_21_gram1057_leftRows.map Grid.ofRows
private theorem box27686_21_gram1057_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1057_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1057_left := by decide +kernel

private def box27686_21_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1057_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1057_right : Option (Grid 12) := box27686_21_gram1057_rightRows.map Grid.ofRows
private theorem box27686_21_gram1057_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1057_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1057_right := by decide +kernel

private def box27686_21_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1057_left.bind (run row27686Orientation.signs 18 0x81939840849384a04031914343713270983084a743a7a0738073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram1058_run0 : Option (Grid 12) := box27686_21_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1058_run0_eq : (box27686_21_gram1057_left.bind (run row27686Orientation.signs 18 0x81939840849384a04031914343713270983084a743a7a0738073a07287a1a471a3717031)) = box27686_21_gram1058_run0 := by decide +kernel

private theorem box27686_21_gram1058_run : box27686_21_gram1057_left.bind (run row27686Orientation.signs 18 0x81939840849384a04031914343713270983084a743a7a0738073a07287a1a471a3717031) = box27686_21_gram1058_run0 :=
  box27686_21_gram1058_run0_eq

private def box27686_21_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1058_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1058_left : Option (Grid 12) := box27686_21_gram1058_leftRows.map Grid.ofRows
private theorem box27686_21_gram1058_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1058_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1058_left := by decide +kernel

private def box27686_21_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1058_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1058_right : Option (Grid 12) := box27686_21_gram1058_rightRows.map Grid.ofRows
private theorem box27686_21_gram1058_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1058_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1058_right := by decide +kernel

private def box27686_21_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1058_left.bind (run row27686Orientation.signs 32 0x8193917497837653637287a181939173765363729174978387a181939174978387a181939174978387a181939174978387a184a15341819354719174978387a175a1a471))).map Grid.toRows)
private def box27686_21_gram1059_run0 : Option (Grid 12) := box27686_21_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1059_run0_eq : (box27686_21_gram1058_left.bind (run row27686Orientation.signs 32 0x8193917497837653637287a181939173765363729174978387a181939174978387a181939174978387a181939174978387a184a15341819354719174978387a175a1a471)) = box27686_21_gram1059_run0 := by decide +kernel

private def box27686_21_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1059_run0.bind (run row27686Orientation.signs 2 0x81939174))).map Grid.toRows)
private def box27686_21_gram1059_run32 : Option (Grid 12) := box27686_21_gram1059_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1059_run32_eq : (box27686_21_gram1059_run0.bind (run row27686Orientation.signs 2 0x81939174)) = box27686_21_gram1059_run32 := by decide +kernel

private theorem box27686_21_gram1059_run : box27686_21_gram1058_left.bind (run row27686Orientation.signs 34 0x8193917497837653637287a181939173765363729174978387a181939174978387a181939174978387a181939174978387a184a15341819354719174978387a175a1a471) = box27686_21_gram1059_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8193917497837653637287a181939173765363729174978387a181939174978387a181939174978387a181939174978387a184a15341819354719174978387a175a1a471 box27686_21_gram1059_run0_eq (box27686_21_gram1059_run32_eq)

private def box27686_21_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1059_run32 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1059_left : Option (Grid 12) := box27686_21_gram1059_leftRows.map Grid.ofRows
private theorem box27686_21_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1059_run32 0 0 3 7 (83264449919583) false = box27686_21_gram1059_left := by decide +kernel

private def box27686_21_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1059_run32 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1059_right : Option (Grid 12) := box27686_21_gram1059_rightRows.map Grid.ofRows
private theorem box27686_21_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1059_run32 0 0 3 7 (83264449919583) true = box27686_21_gram1059_right := by decide +kernel

private def box27686_21_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1059_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b8867561758573827387a19671857186217621984061a581938273527391732173a65376536352847197314031327091748493978352738073637287a1a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1060_run0 : Option (Grid 12) := box27686_21_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1060_run0_eq : (box27686_21_gram1059_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b8867561758573827387a19671857186217621984061a581938273527391732173a65376536352847197314031327091748493978352738073637287a1a3715371437170313270)) = box27686_21_gram1060_run0 := by decide +kernel

private def box27686_21_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1060_run0.bind (run row27686Orientation.signs 9 0x856286718261762186b996b8867561758573))).map Grid.toRows)
private def box27686_21_gram1060_run32 : Option (Grid 12) := box27686_21_gram1060_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1060_run32_eq : (box27686_21_gram1060_run0.bind (run row27686Orientation.signs 9 0x856286718261762186b996b8867561758573)) = box27686_21_gram1060_run32 := by decide +kernel

private theorem box27686_21_gram1060_run : box27686_21_gram1059_left.bind (run row27686Orientation.signs 41 0x856286718261762186b996b8867561758573827387a19671857186217621984061a581938273527391732173a65376536352847197314031327091748493978352738073637287a1a3715371437170313270) = box27686_21_gram1060_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x856286718261762186b996b8867561758573827387a19671857186217621984061a581938273527391732173a65376536352847197314031327091748493978352738073637287a1a3715371437170313270 box27686_21_gram1060_run0_eq (box27686_21_gram1060_run32_eq)

def box27686_21_gram1060 : Tree 12 := .close 41 0x856286718261762186b996b8867561758573827387a19671857186217621984061a581938273527391732173a65376536352847197314031327091748493978352738073637287a1a3715371437170313270
private theorem box27686_21_gram1060_checked : box27686_21_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1059_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1060_run (by decide +kernel)

private def box27686_21_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1059_right.bind (run row27686Orientation.signs 32 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1847190318490984061a59174978381738073a6537653635287a1849381935273917381732173637253414031327043a791749783765387a18471a37153717031))).map Grid.toRows)
private def box27686_21_gram1061_run0 : Option (Grid 12) := box27686_21_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1061_run0_eq : (box27686_21_gram1059_right.bind (run row27686Orientation.signs 32 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1847190318490984061a59174978381738073a6537653635287a1849381935273917381732173637253414031327043a791749783765387a18471a37153717031)) = box27686_21_gram1061_run0 := by decide +kernel

private def box27686_21_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1061_run0.bind (run row27686Orientation.signs 32 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1))).map Grid.toRows)
private def box27686_21_gram1061_run32 : Option (Grid 12) := box27686_21_gram1061_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1061_run32_eq : (box27686_21_gram1061_run0.bind (run row27686Orientation.signs 32 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1)) = box27686_21_gram1061_run32 := by decide +kernel

private def box27686_21_gram1061_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1061_run32.bind (run row27686Orientation.signs 8 0x95767695967597657632967195716371))).map Grid.toRows)
private def box27686_21_gram1061_run64 : Option (Grid 12) := box27686_21_gram1061_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1061_run64_eq : (box27686_21_gram1061_run32.bind (run row27686Orientation.signs 8 0x95767695967597657632967195716371)) = box27686_21_gram1061_run64 := by decide +kernel

private theorem box27686_21_gram1061_run : box27686_21_gram1059_right.bind (run row27686Orientation.signs 72 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1847190318490984061a59174978381738073a6537653635287a1849381935273917381732173637253414031327043a791749783765387a18471a37153717031) = box27686_21_gram1061_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1847190318490984061a59174978381738073a6537653635287a1849381935273917381732173637253414031327043a791749783765387a18471a37153717031 box27686_21_gram1061_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1 box27686_21_gram1061_run32_eq (box27686_21_gram1061_run64_eq))

def box27686_21_gram1061 : Tree 12 := .close 72 0x9576769596759765763296719571637195419731762163b996b8b398867561759174978391737632857185418490984063b996b8b39887a18471903186218490984081939783827391738173807387a1847190318490984061a59174978381738073a6537653635287a1849381935273917381732173637253414031327043a791749783765387a18471a37153717031
private theorem box27686_21_gram1061_checked : box27686_21_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1059_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1061_run (by decide +kernel)

def box27686_21_gram1059 : Tree 12 := .split 34 0x8193917497837653637287a181939173765363729174978387a181939174978387a181939174978387a181939174978387a184a15341819354719174978387a175a1a471 3 7 (83264449919583) box27686_21_gram1060 box27686_21_gram1061
private theorem box27686_21_gram1059_checked : box27686_21_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1058_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1059_run box27686_21_gram1059_left_eq box27686_21_gram1059_right_eq box27686_21_gram1060_checked box27686_21_gram1061_checked

private def box27686_21_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1058_right.bind (run row27686Orientation.signs 8 0x7653637276536372537175a154a1a471))).map Grid.toRows)
private def box27686_21_gram1062_run0 : Option (Grid 12) := box27686_21_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1062_run0_eq : (box27686_21_gram1058_right.bind (run row27686Orientation.signs 8 0x7653637276536372537175a154a1a471)) = box27686_21_gram1062_run0 := by decide +kernel

private theorem box27686_21_gram1062_run : box27686_21_gram1058_right.bind (run row27686Orientation.signs 8 0x7653637276536372537175a154a1a471) = box27686_21_gram1062_run0 :=
  box27686_21_gram1062_run0_eq

private def box27686_21_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1062_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1062_left : Option (Grid 12) := box27686_21_gram1062_leftRows.map Grid.ofRows
private theorem box27686_21_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1062_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1062_left := by decide +kernel

private def box27686_21_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1062_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1062_right : Option (Grid 12) := box27686_21_gram1062_rightRows.map Grid.ofRows
private theorem box27686_21_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1062_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1062_right := by decide +kernel

private def box27686_21_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1062_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b886756175978385738073975387a18471954185418621762184a0984061a584938193827321738073a65376539143635287a184a1403184a0327043a781935273a07391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1063_run0 : Option (Grid 12) := box27686_21_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1063_run0_eq : (box27686_21_gram1062_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b886756175978385738073975387a18471954185418621762184a0984061a584938193827321738073a65376539143635287a184a1403184a0327043a781935273a07391436372a072a3715371437170313270)) = box27686_21_gram1063_run0 := by decide +kernel

private def box27686_21_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1063_run0.bind (run row27686Orientation.signs 15 0x98b6967186717621984096b886756175978385738073975387a184719541))).map Grid.toRows)
private def box27686_21_gram1063_run32 : Option (Grid 12) := box27686_21_gram1063_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1063_run32_eq : (box27686_21_gram1063_run0.bind (run row27686Orientation.signs 15 0x98b6967186717621984096b886756175978385738073975387a184719541)) = box27686_21_gram1063_run32 := by decide +kernel

private theorem box27686_21_gram1063_run : box27686_21_gram1062_left.bind (run row27686Orientation.signs 47 0x98b6967186717621984096b886756175978385738073975387a18471954185418621762184a0984061a584938193827321738073a65376539143635287a184a1403184a0327043a781935273a07391436372a072a3715371437170313270) = box27686_21_gram1063_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967186717621984096b886756175978385738073975387a18471954185418621762184a0984061a584938193827321738073a65376539143635287a184a1403184a0327043a781935273a07391436372a072a3715371437170313270 box27686_21_gram1063_run0_eq (box27686_21_gram1063_run32_eq)

def box27686_21_gram1063 : Tree 12 := .close 47 0x98b6967186717621984096b886756175978385738073975387a18471954185418621762184a0984061a584938193827321738073a65376539143635287a184a1403184a0327043a781935273a07391436372a072a3715371437170313270
private theorem box27686_21_gram1063_checked : box27686_21_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1062_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1063_run (by decide +kernel)

private def box27686_21_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1062_right.bind (run row27686Orientation.signs 32 0x409898b696718671762196b861758621762161a5a62161a59783a621984061a5a6537653635284a082738073637287a184938193a27352732173765391436372327043a7a073a37153717031))).map Grid.toRows)
private def box27686_21_gram1064_run0 : Option (Grid 12) := box27686_21_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1064_run0_eq : (box27686_21_gram1062_right.bind (run row27686Orientation.signs 32 0x409898b696718671762196b861758621762161a5a62161a59783a621984061a5a6537653635284a082738073637287a184938193a27352732173765391436372327043a7a073a37153717031)) = box27686_21_gram1064_run0 := by decide +kernel

private def box27686_21_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1064_run0.bind (run row27686Orientation.signs 6 0x409898b696718671762196b8))).map Grid.toRows)
private def box27686_21_gram1064_run32 : Option (Grid 12) := box27686_21_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1064_run32_eq : (box27686_21_gram1064_run0.bind (run row27686Orientation.signs 6 0x409898b696718671762196b8)) = box27686_21_gram1064_run32 := by decide +kernel

private theorem box27686_21_gram1064_run : box27686_21_gram1062_right.bind (run row27686Orientation.signs 38 0x409898b696718671762196b861758621762161a5a62161a59783a621984061a5a6537653635284a082738073637287a184938193a27352732173765391436372327043a7a073a37153717031) = box27686_21_gram1064_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696718671762196b861758621762161a5a62161a59783a621984061a5a6537653635284a082738073637287a184938193a27352732173765391436372327043a7a073a37153717031 box27686_21_gram1064_run0_eq (box27686_21_gram1064_run32_eq)

def box27686_21_gram1064 : Tree 12 := .close 38 0x409898b696718671762196b861758621762161a5a62161a59783a621984061a5a6537653635284a082738073637287a184938193a27352732173765391436372327043a7a073a37153717031
private theorem box27686_21_gram1064_checked : box27686_21_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1062_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1064_run (by decide +kernel)

def box27686_21_gram1062 : Tree 12 := .split 8 0x7653637276536372537175a154a1a471 3 7 (83264449919583) box27686_21_gram1063 box27686_21_gram1064
private theorem box27686_21_gram1062_checked : box27686_21_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1058_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1062_run box27686_21_gram1062_left_eq box27686_21_gram1062_right_eq box27686_21_gram1063_checked box27686_21_gram1064_checked

def box27686_21_gram1058 : Tree 12 := .split 18 0x81939840849384a04031914343713270983084a743a7a0738073a07287a1a471a3717031 1 10 (104969822908416) box27686_21_gram1059 box27686_21_gram1062
private theorem box27686_21_gram1058_checked : box27686_21_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1057_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1058_run box27686_21_gram1058_left_eq box27686_21_gram1058_right_eq box27686_21_gram1059_checked box27686_21_gram1062_checked

private def box27686_21_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1057_right.bind (run row27686Orientation.signs 3 0x327054717031))).map Grid.toRows)
private def box27686_21_gram1065_run0 : Option (Grid 12) := box27686_21_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1065_run0_eq : (box27686_21_gram1057_right.bind (run row27686Orientation.signs 3 0x327054717031)) = box27686_21_gram1065_run0 := by decide +kernel

private theorem box27686_21_gram1065_run : box27686_21_gram1057_right.bind (run row27686Orientation.signs 3 0x327054717031) = box27686_21_gram1065_run0 :=
  box27686_21_gram1065_run0_eq

private def box27686_21_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1065_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1065_left : Option (Grid 12) := box27686_21_gram1065_leftRows.map Grid.ofRows
private theorem box27686_21_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1065_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1065_left := by decide +kernel

private def box27686_21_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1065_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1065_right : Option (Grid 12) := box27686_21_gram1065_rightRows.map Grid.ofRows
private theorem box27686_21_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1065_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1065_right := by decide +kernel

private def box27686_21_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1065_left.bind (run row27686Orientation.signs 8 0x63208173607287a1547175a154a1a471))).map Grid.toRows)
private def box27686_21_gram1066_run0 : Option (Grid 12) := box27686_21_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1066_run0_eq : (box27686_21_gram1065_left.bind (run row27686Orientation.signs 8 0x63208173607287a1547175a154a1a471)) = box27686_21_gram1066_run0 := by decide +kernel

private theorem box27686_21_gram1066_run : box27686_21_gram1065_left.bind (run row27686Orientation.signs 8 0x63208173607287a1547175a154a1a471) = box27686_21_gram1066_run0 :=
  box27686_21_gram1066_run0_eq

private def box27686_21_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1066_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1066_left : Option (Grid 12) := box27686_21_gram1066_leftRows.map Grid.ofRows
private theorem box27686_21_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1066_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1066_left := by decide +kernel

private def box27686_21_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1066_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1066_right : Option (Grid 12) := box27686_21_gram1066_rightRows.map Grid.ofRows
private theorem box27686_21_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1066_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1066_right := by decide +kernel

private def box27686_21_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1066_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783967186717621984096b8617597838173807387a184a1867195417621983084a761a5817321738073a65376539143635287a14051327043a752738173507387a1a371537170313270))).map Grid.toRows)
private def box27686_21_gram1067_run0 : Option (Grid 12) := box27686_21_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1067_run0_eq : (box27686_21_gram1066_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783967186717621984096b8617597838173807387a184a1867195417621983084a761a5817321738073a65376539143635287a14051327043a752738173507387a1a371537170313270)) = box27686_21_gram1067_run0 := by decide +kernel

private def box27686_21_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1067_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b69675617597839671867176219840))).map Grid.toRows)
private def box27686_21_gram1067_run32 : Option (Grid 12) := box27686_21_gram1067_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1067_run32_eq : (box27686_21_gram1067_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b69675617597839671867176219840)) = box27686_21_gram1067_run32 := by decide +kernel

private theorem box27686_21_gram1067_run : box27686_21_gram1066_left.bind (run row27686Orientation.signs 45 0x70627681608186b996b898b6967561759783967186717621984096b8617597838173807387a184a1867195417621983084a761a5817321738073a65376539143635287a14051327043a752738173507387a1a371537170313270) = box27686_21_gram1067_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x70627681608186b996b898b6967561759783967186717621984096b8617597838173807387a184a1867195417621983084a761a5817321738073a65376539143635287a14051327043a752738173507387a1a371537170313270 box27686_21_gram1067_run0_eq (box27686_21_gram1067_run32_eq)

def box27686_21_gram1067 : Tree 12 := .close 45 0x70627681608186b996b898b6967561759783967186717621984096b8617597838173807387a184a1867195417621983084a761a5817321738073a65376539143635287a14051327043a752738173507387a1a371537170313270
private theorem box27686_21_gram1067_checked : box27686_21_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1066_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1067_run (by decide +kernel)

private def box27686_21_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1066_right.bind (run row27686Orientation.signs 32 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173807387a184a186719541762184a0983061a5817321738073a65376539143635287a140515031327043a752738173a0735073a07287a18471a371537170313270))).map Grid.toRows)
private def box27686_21_gram1068_run0 : Option (Grid 12) := box27686_21_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1068_run0_eq : (box27686_21_gram1066_right.bind (run row27686Orientation.signs 32 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173807387a184a186719541762184a0983061a5817321738073a65376539143635287a140515031327043a752738173a0735073a07287a18471a371537170313270)) = box27686_21_gram1068_run0 := by decide +kernel

private def box27686_21_gram1068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1068_run0.bind (run row27686Orientation.signs 32 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173))).map Grid.toRows)
private def box27686_21_gram1068_run32 : Option (Grid 12) := box27686_21_gram1068_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1068_run32_eq : (box27686_21_gram1068_run0.bind (run row27686Orientation.signs 32 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173)) = box27686_21_gram1068_run32 := by decide +kernel

private def box27686_21_gram1068_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1068_run32.bind (run row27686Orientation.signs 2 0x80646493))).map Grid.toRows)
private def box27686_21_gram1068_run64 : Option (Grid 12) := box27686_21_gram1068_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1068_run64_eq : (box27686_21_gram1068_run32.bind (run row27686Orientation.signs 2 0x80646493)) = box27686_21_gram1068_run64 := by decide +kernel

private theorem box27686_21_gram1068_run : box27686_21_gram1066_right.bind (run row27686Orientation.signs 66 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173807387a184a186719541762184a0983061a5817321738073a65376539143635287a140515031327043a752738173a0735073a07287a18471a371537170313270) = box27686_21_gram1068_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173807387a184a186719541762184a0983061a5817321738073a65376539143635287a140515031327043a752738173a0735073a07287a18471a371537170313270 box27686_21_gram1068_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173 box27686_21_gram1068_run32_eq (box27686_21_gram1068_run64_eq))

def box27686_21_gram1068 : Tree 12 := .close 66 0x806464939683608263728072607264a1a6817681a6718671826186b996b863a898b664a596756175978387a1a671967186717621984096b8867561759783857382738173807387a184a186719541762184a0983061a5817321738073a65376539143635287a140515031327043a752738173a0735073a07287a18471a371537170313270
private theorem box27686_21_gram1068_checked : box27686_21_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1066_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1068_run (by decide +kernel)

def box27686_21_gram1066 : Tree 12 := .split 8 0x63208173607287a1547175a154a1a471 3 7 (83264449919583) box27686_21_gram1067 box27686_21_gram1068
private theorem box27686_21_gram1066_checked : box27686_21_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1065_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1066_run box27686_21_gram1066_left_eq box27686_21_gram1066_right_eq box27686_21_gram1067_checked box27686_21_gram1068_checked

private def box27686_21_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1065_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1403143a787a3817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1069_run0 : Option (Grid 12) := box27686_21_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1069_run0_eq : (box27686_21_gram1065_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1403143a787a3817387a175a154a1a471a371)) = box27686_21_gram1069_run0 := by decide +kernel

private theorem box27686_21_gram1069_run : box27686_21_gram1065_right.bind (run row27686Orientation.signs 13 0x817387a1817387a1403143a787a3817387a175a154a1a471a371) = box27686_21_gram1069_run0 :=
  box27686_21_gram1069_run0_eq

private def box27686_21_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1069_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1069_left : Option (Grid 12) := box27686_21_gram1069_leftRows.map Grid.ofRows
private theorem box27686_21_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1069_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1069_left := by decide +kernel

private def box27686_21_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1069_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1069_right : Option (Grid 12) := box27686_21_gram1069_rightRows.map Grid.ofRows
private theorem box27686_21_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1069_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1069_right := by decide +kernel

private def box27686_21_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1069_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a1857195418621762184a032a0984061a5a2738273817321738073a653765391436352403184a03270632084a743a787a35273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_21_gram1070_run0 : Option (Grid 12) := box27686_21_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1070_run0_eq : (box27686_21_gram1069_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a1857195418621762184a032a0984061a5a2738273817321738073a653765391436352403184a03270632084a743a787a35273a0738073a0726072a371537170313270)) = box27686_21_gram1070_run0 := by decide +kernel

private def box27686_21_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1070_run0.bind (run row27686Orientation.signs 24 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a18571))).map Grid.toRows)
private def box27686_21_gram1070_run32 : Option (Grid 12) := box27686_21_gram1070_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1070_run32_eq : (box27686_21_gram1070_run0.bind (run row27686Orientation.signs 24 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a18571)) = box27686_21_gram1070_run32 := by decide +kernel

private theorem box27686_21_gram1070_run : box27686_21_gram1069_left.bind (run row27686Orientation.signs 56 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a1857195418621762184a032a0984061a5a2738273817321738073a653765391436352403184a03270632084a743a787a35273a0738073a0726072a371537170313270) = box27686_21_gram1070_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a1857195418621762184a032a0984061a5a2738273817321738073a653765391436352403184a03270632084a743a787a35273a0738073a0726072a371537170313270 box27686_21_gram1070_run0_eq (box27686_21_gram1070_run32_eq)

def box27686_21_gram1070 : Tree 12 := .close 56 0x70627681608186b996b898b6967561759783967186717621984096b8867561758573817321738073975387a184a1857195418621762184a032a0984061a5a2738273817321738073a653765391436352403184a03270632084a743a787a35273a0738073a0726072a371537170313270
private theorem box27686_21_gram1070_checked : box27686_21_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1069_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1070_run (by decide +kernel)

private def box27686_21_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1069_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a14051954185418621762184a0984061a58273817321738073a65376539143635287a150a1403184a03270632084a743a787a352738173a07380735073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_21_gram1071_run0 : Option (Grid 12) := box27686_21_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1071_run0_eq : (box27686_21_gram1069_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a14051954185418621762184a0984061a58273817321738073a65376539143635287a150a1403184a03270632084a743a787a352738173a07380735073a072607287a1a371537170313270)) = box27686_21_gram1071_run0 := by decide +kernel

private def box27686_21_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1071_run0.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a140519541854186217621))).map Grid.toRows)
private def box27686_21_gram1071_run32 : Option (Grid 12) := box27686_21_gram1071_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1071_run32_eq : (box27686_21_gram1071_run0.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a140519541854186217621)) = box27686_21_gram1071_run32 := by decide +kernel

private def box27686_21_gram1071_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1071_run32.bind (run row27686Orientation.signs 3 0x608280726072))).map Grid.toRows)
private def box27686_21_gram1071_run64 : Option (Grid 12) := box27686_21_gram1071_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1071_run64_eq : (box27686_21_gram1071_run32.bind (run row27686Orientation.signs 3 0x608280726072)) = box27686_21_gram1071_run64 := by decide +kernel

private theorem box27686_21_gram1071_run : box27686_21_gram1069_right.bind (run row27686Orientation.signs 67 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a14051954185418621762184a0984061a58273817321738073a65376539143635287a150a1403184a03270632084a743a787a352738173a07380735073a072607287a1a371537170313270) = box27686_21_gram1071_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a14051954185418621762184a0984061a58273817321738073a65376539143635287a150a1403184a03270632084a743a787a352738173a07380735073a072607287a1a371537170313270 box27686_21_gram1071_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a140519541854186217621 box27686_21_gram1071_run32_eq (box27686_21_gram1071_run64_eq))

def box27686_21_gram1071 : Tree 12 := .close 67 0x60828072607270627681608186718261762186b996b898b69675617597838273807387a186717621984096b886756175857381738073975387a184a14051954185418621762184a0984061a58273817321738073a65376539143635287a150a1403184a03270632084a743a787a352738173a07380735073a072607287a1a371537170313270
private theorem box27686_21_gram1071_checked : box27686_21_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1069_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1071_run (by decide +kernel)

def box27686_21_gram1069 : Tree 12 := .split 13 0x817387a1817387a1403143a787a3817387a175a154a1a471a371 3 7 (83264449919583) box27686_21_gram1070 box27686_21_gram1071
private theorem box27686_21_gram1069_checked : box27686_21_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1065_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1069_run box27686_21_gram1069_left_eq box27686_21_gram1069_right_eq box27686_21_gram1070_checked box27686_21_gram1071_checked

def box27686_21_gram1065 : Tree 12 := .split 3 0x327054717031 1 10 (104969822908416) box27686_21_gram1066 box27686_21_gram1069
private theorem box27686_21_gram1065_checked : box27686_21_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1057_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1065_run box27686_21_gram1065_left_eq box27686_21_gram1065_right_eq box27686_21_gram1066_checked box27686_21_gram1069_checked

def box27686_21_gram1057 : Tree 12 := .split 2 0x87a3a371 1 7 (-36381919437511) box27686_21_gram1058 box27686_21_gram1065
theorem box27686_21_gram1057_checked : box27686_21_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1041_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1057_run box27686_21_gram1057_left_eq box27686_21_gram1057_right_eq box27686_21_gram1058_checked box27686_21_gram1065_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
