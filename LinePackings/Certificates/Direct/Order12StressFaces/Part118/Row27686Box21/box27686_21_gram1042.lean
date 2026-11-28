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
private theorem box27686_21_gram1042_run : box27686_21_gram1041_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1041_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1041_left

private def box27686_21_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1041_left 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1042_left : Option (Grid 12) := box27686_21_gram1042_leftRows.map Grid.ofRows
private theorem box27686_21_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1041_left 0 0 1 7 (-36381919437511) false = box27686_21_gram1042_left := by decide +kernel

private def box27686_21_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1041_left 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1042_right : Option (Grid 12) := box27686_21_gram1042_rightRows.map Grid.ofRows
private theorem box27686_21_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1041_left 0 0 1 7 (-36381919437511) true = box27686_21_gram1042_right := by decide +kernel

private def box27686_21_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1042_left.bind (run row27686Orientation.signs 19 0x84939840403184a080739143637243714031327084a743a787a3a073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram1043_run0 : Option (Grid 12) := box27686_21_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1043_run0_eq : (box27686_21_gram1042_left.bind (run row27686Orientation.signs 19 0x84939840403184a080739143637243714031327084a743a787a3a073a07287a1a471a3717031)) = box27686_21_gram1043_run0 := by decide +kernel

private theorem box27686_21_gram1043_run : box27686_21_gram1042_left.bind (run row27686Orientation.signs 19 0x84939840403184a080739143637243714031327084a743a787a3a073a07287a1a471a3717031) = box27686_21_gram1043_run0 :=
  box27686_21_gram1043_run0_eq

private def box27686_21_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1043_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1043_left : Option (Grid 12) := box27686_21_gram1043_leftRows.map Grid.ofRows
private theorem box27686_21_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1043_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1043_left := by decide +kernel

private def box27686_21_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1043_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1043_right : Option (Grid 12) := box27686_21_gram1043_rightRows.map Grid.ofRows
private theorem box27686_21_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1043_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1043_right := by decide +kernel

private def box27686_21_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1043_left.bind (run row27686Orientation.signs 32 0x9174978387a1819391739174978387a1819391739174978387a181939174978387a1819391749783527387a1534181939843637284a154715371984084a781738073765387a175a1a471))).map Grid.toRows)
private def box27686_21_gram1044_run0 : Option (Grid 12) := box27686_21_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1044_run0_eq : (box27686_21_gram1043_left.bind (run row27686Orientation.signs 32 0x9174978387a1819391739174978387a1819391739174978387a181939174978387a1819391749783527387a1534181939843637284a154715371984084a781738073765387a175a1a471)) = box27686_21_gram1044_run0 := by decide +kernel

private def box27686_21_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1044_run0.bind (run row27686Orientation.signs 5 0x9174978387a181939173))).map Grid.toRows)
private def box27686_21_gram1044_run32 : Option (Grid 12) := box27686_21_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1044_run32_eq : (box27686_21_gram1044_run0.bind (run row27686Orientation.signs 5 0x9174978387a181939173)) = box27686_21_gram1044_run32 := by decide +kernel

private theorem box27686_21_gram1044_run : box27686_21_gram1043_left.bind (run row27686Orientation.signs 37 0x9174978387a1819391739174978387a1819391739174978387a181939174978387a1819391749783527387a1534181939843637284a154715371984084a781738073765387a175a1a471) = box27686_21_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9174978387a1819391739174978387a1819391739174978387a181939174978387a1819391749783527387a1534181939843637284a154715371984084a781738073765387a175a1a471 box27686_21_gram1044_run0_eq (box27686_21_gram1044_run32_eq)

private def box27686_21_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1044_run32 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1044_left : Option (Grid 12) := box27686_21_gram1044_leftRows.map Grid.ofRows
private theorem box27686_21_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1044_run32 0 0 3 7 (71398999615279) false = box27686_21_gram1044_left := by decide +kernel

private def box27686_21_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1044_run32 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1044_right : Option (Grid 12) := box27686_21_gram1044_rightRows.map Grid.ofRows
private theorem box27686_21_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1044_run32 0 0 3 7 (71398999615279) true = box27686_21_gram1044_right := by decide +kernel

private def box27686_21_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1044_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186217621984096b861a59174978382735273817321738073a6537653635287a1847186213270984061a5849382735273817321738073a65363528471a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1045_run0 : Option (Grid 12) := box27686_21_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1045_run0_eq : (box27686_21_gram1044_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186217621984096b861a59174978382735273817321738073a6537653635287a1847186213270984061a5849382735273817321738073a65363528471a3715371437170313270)) = box27686_21_gram1045_run0 := by decide +kernel

private def box27686_21_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1045_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6635296719731862176219840))).map Grid.toRows)
private def box27686_21_gram1045_run32 : Option (Grid 12) := box27686_21_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1045_run32_eq : (box27686_21_gram1045_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6635296719731862176219840)) = box27686_21_gram1045_run32 := by decide +kernel

private theorem box27686_21_gram1045_run : box27686_21_gram1044_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b663529671973186217621984096b861a59174978382735273817321738073a6537653635287a1847186213270984061a5849382735273817321738073a65363528471a3715371437170313270) = box27686_21_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b663529671973186217621984096b861a59174978382735273817321738073a6537653635287a1847186213270984061a5849382735273817321738073a65363528471a3715371437170313270 box27686_21_gram1045_run0_eq (box27686_21_gram1045_run32_eq)

def box27686_21_gram1045 : Tree 12 := .close 42 0x63b996b8b39898b663529671973186217621984096b861a59174978382735273817321738073a6537653635287a1847186213270984061a5849382735273817321738073a65363528471a3715371437170313270
private theorem box27686_21_gram1045_checked : box27686_21_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1045_run (by decide +kernel)

private def box27686_21_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1044_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617581938273917387a19671973186217621984096b861a59174819397838273917321738073a653635287a184715341403186213270984061a5917484938193978382735273917321738073a653765363528471a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1046_run0 : Option (Grid 12) := box27686_21_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1046_run0_eq : (box27686_21_gram1044_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617581938273917387a19671973186217621984096b861a59174819397838273917321738073a653635287a184715341403186213270984061a5917484938193978382735273917321738073a653765363528471a3715371437170313270)) = box27686_21_gram1046_run0 := by decide +kernel

private def box27686_21_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1046_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917481939783))).map Grid.toRows)
private def box27686_21_gram1046_run32 : Option (Grid 12) := box27686_21_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1046_run32_eq : (box27686_21_gram1046_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917481939783)) = box27686_21_gram1046_run32 := by decide +kernel

private theorem box27686_21_gram1046_run : box27686_21_gram1044_right.bind (run row27686Orientation.signs 51 0x862186b996b898b6617581938273917387a19671973186217621984096b861a59174819397838273917321738073a653635287a184715341403186213270984061a5917484938193978382735273917321738073a653765363528471a3715371437170313270) = box27686_21_gram1046_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b6617581938273917387a19671973186217621984096b861a59174819397838273917321738073a653635287a184715341403186213270984061a5917484938193978382735273917321738073a653765363528471a3715371437170313270 box27686_21_gram1046_run0_eq (box27686_21_gram1046_run32_eq)

def box27686_21_gram1046 : Tree 12 := .close 51 0x862186b996b898b6617581938273917387a19671973186217621984096b861a59174819397838273917321738073a653635287a184715341403186213270984061a5917484938193978382735273917321738073a653765363528471a3715371437170313270
private theorem box27686_21_gram1046_checked : box27686_21_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1046_run (by decide +kernel)

def box27686_21_gram1044 : Tree 12 := .split 37 0x9174978387a1819391739174978387a1819391739174978387a181939174978387a1819391749783527387a1534181939843637284a154715371984084a781738073765387a175a1a471 3 7 (71398999615279) box27686_21_gram1045 box27686_21_gram1046
private theorem box27686_21_gram1044_checked : box27686_21_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1044_run box27686_21_gram1044_left_eq box27686_21_gram1044_right_eq box27686_21_gram1045_checked box27686_21_gram1046_checked

private def box27686_21_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1043_right.bind (run row27686Orientation.signs 17 0x984084a18193984084a0807387a18173914387a1547143a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1047_run0 : Option (Grid 12) := box27686_21_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1047_run0_eq : (box27686_21_gram1043_right.bind (run row27686Orientation.signs 17 0x984084a18193984084a0807387a18173914387a1547143a787a3a07375a1a471a371)) = box27686_21_gram1047_run0 := by decide +kernel

private theorem box27686_21_gram1047_run : box27686_21_gram1043_right.bind (run row27686Orientation.signs 17 0x984084a18193984084a0807387a18173914387a1547143a787a3a07375a1a471a371) = box27686_21_gram1047_run0 :=
  box27686_21_gram1047_run0_eq

private def box27686_21_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1047_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1047_left : Option (Grid 12) := box27686_21_gram1047_leftRows.map Grid.ofRows
private theorem box27686_21_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1047_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1047_left := by decide +kernel

private def box27686_21_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1047_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1047_right : Option (Grid 12) := box27686_21_gram1047_rightRows.map Grid.ofRows
private theorem box27686_21_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1047_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1047_right := by decide +kernel

private def box27686_21_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1047_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8617587a19671973186217621984061a597838273817321738073a65376539143635287a184a153414031327043a78493819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1048_run0 : Option (Grid 12) := box27686_21_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1048_run0_eq : (box27686_21_gram1047_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8617587a19671973186217621984061a597838273817321738073a65376539143635287a184a153414031327043a78493819352739143a3715371437170313270)) = box27686_21_gram1048_run0 := by decide +kernel

private def box27686_21_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1048_run0.bind (run row27686Orientation.signs 10 0x6082807260727681608186718261762186b996b8))).map Grid.toRows)
private def box27686_21_gram1048_run32 : Option (Grid 12) := box27686_21_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1048_run32_eq : (box27686_21_gram1048_run0.bind (run row27686Orientation.signs 10 0x6082807260727681608186718261762186b996b8)) = box27686_21_gram1048_run32 := by decide +kernel

private theorem box27686_21_gram1048_run : box27686_21_gram1047_left.bind (run row27686Orientation.signs 42 0x6082807260727681608186718261762186b996b8617587a19671973186217621984061a597838273817321738073a65376539143635287a184a153414031327043a78493819352739143a3715371437170313270) = box27686_21_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6082807260727681608186718261762186b996b8617587a19671973186217621984061a597838273817321738073a65376539143635287a184a153414031327043a78493819352739143a3715371437170313270 box27686_21_gram1048_run0_eq (box27686_21_gram1048_run32_eq)

def box27686_21_gram1048 : Tree 12 := .close 42 0x6082807260727681608186718261762186b996b8617587a19671973186217621984061a597838273817321738073a65376539143635287a184a153414031327043a78493819352739143a3715371437170313270
private theorem box27686_21_gram1048_checked : box27686_21_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1047_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1048_run (by decide +kernel)

private def box27686_21_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1047_right.bind (run row27686Orientation.signs 31 0x98b696718671762196b86175975387a1954186217621984061a5849381939783827321738073a653765391436352327043a787a35273a371537170313270))).map Grid.toRows)
private def box27686_21_gram1049_run0 : Option (Grid 12) := box27686_21_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1049_run0_eq : (box27686_21_gram1047_right.bind (run row27686Orientation.signs 31 0x98b696718671762196b86175975387a1954186217621984061a5849381939783827321738073a653765391436352327043a787a35273a371537170313270)) = box27686_21_gram1049_run0 := by decide +kernel

private theorem box27686_21_gram1049_run : box27686_21_gram1047_right.bind (run row27686Orientation.signs 31 0x98b696718671762196b86175975387a1954186217621984061a5849381939783827321738073a653765391436352327043a787a35273a371537170313270) = box27686_21_gram1049_run0 :=
  box27686_21_gram1049_run0_eq

def box27686_21_gram1049 : Tree 12 := .close 31 0x98b696718671762196b86175975387a1954186217621984061a5849381939783827321738073a653765391436352327043a787a35273a371537170313270
private theorem box27686_21_gram1049_checked : box27686_21_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1047_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1049_run (by decide +kernel)

def box27686_21_gram1047 : Tree 12 := .split 17 0x984084a18193984084a0807387a18173914387a1547143a787a3a07375a1a471a371 3 7 (71398999615279) box27686_21_gram1048 box27686_21_gram1049
private theorem box27686_21_gram1047_checked : box27686_21_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1043_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1047_run box27686_21_gram1047_left_eq box27686_21_gram1047_right_eq box27686_21_gram1048_checked box27686_21_gram1049_checked

def box27686_21_gram1043 : Tree 12 := .split 19 0x84939840403184a080739143637243714031327084a743a787a3a073a07287a1a471a3717031 1 10 (104969822908416) box27686_21_gram1044 box27686_21_gram1047
private theorem box27686_21_gram1043_checked : box27686_21_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1042_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1043_run box27686_21_gram1043_left_eq box27686_21_gram1043_right_eq box27686_21_gram1044_checked box27686_21_gram1047_checked

private def box27686_21_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1042_right.bind (run row27686Orientation.signs 11 0x21306320217360725371327087a375a1a37143717031))).map Grid.toRows)
private def box27686_21_gram1050_run0 : Option (Grid 12) := box27686_21_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1050_run0_eq : (box27686_21_gram1042_right.bind (run row27686Orientation.signs 11 0x21306320217360725371327087a375a1a37143717031)) = box27686_21_gram1050_run0 := by decide +kernel

private theorem box27686_21_gram1050_run : box27686_21_gram1042_right.bind (run row27686Orientation.signs 11 0x21306320217360725371327087a375a1a37143717031) = box27686_21_gram1050_run0 :=
  box27686_21_gram1050_run0_eq

private def box27686_21_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1050_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1050_left : Option (Grid 12) := box27686_21_gram1050_leftRows.map Grid.ofRows
private theorem box27686_21_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1050_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1050_left := by decide +kernel

private def box27686_21_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1050_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1050_right : Option (Grid 12) := box27686_21_gram1050_rightRows.map Grid.ofRows
private theorem box27686_21_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1050_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1050_right := by decide +kernel

private def box27686_21_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1050_left.bind (run row27686Orientation.signs 32 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621321061758173217387a1405195417621321084a761a5817321735073a65376539143635287a154715371321043a752738173217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_21_gram1051_run0 : Option (Grid 12) := box27686_21_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1051_run0_eq : (box27686_21_gram1050_left.bind (run row27686Orientation.signs 32 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621321061758173217387a1405195417621321084a761a5817321735073a65376539143635287a154715371321043a752738173217387a175a154a1a471a3713210)) = box27686_21_gram1051_run0 := by decide +kernel

private def box27686_21_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1051_run0.bind (run row27686Orientation.signs 16 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621))).map Grid.toRows)
private def box27686_21_gram1051_run32 : Option (Grid 12) := box27686_21_gram1051_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1051_run32_eq : (box27686_21_gram1051_run0.bind (run row27686Orientation.signs 16 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621)) = box27686_21_gram1051_run32 := by decide +kernel

private theorem box27686_21_gram1051_run : box27686_21_gram1050_left.bind (run row27686Orientation.signs 48 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621321061758173217387a1405195417621321084a761a5817321735073a65376539143635287a154715371321043a752738173217387a175a154a1a471a3713210) = box27686_21_gram1051_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621321061758173217387a1405195417621321084a761a5817321735073a65376539143635287a154715371321043a752738173217387a175a154a1a471a3713210 box27686_21_gram1051_run0_eq (box27686_21_gram1051_run32_eq)

private def box27686_21_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1051_run32 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1051_left : Option (Grid 12) := box27686_21_gram1051_leftRows.map Grid.ofRows
private theorem box27686_21_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1051_run32 0 0 3 7 (71398999615279) false = box27686_21_gram1051_left := by decide +kernel

private def box27686_21_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1051_run32 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1051_right : Option (Grid 12) := box27686_21_gram1051_rightRows.map Grid.ofRows
private theorem box27686_21_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1051_run32 0 0 3 7 (71398999615279) true = box27686_21_gram1051_right := by decide +kernel

private def box27686_21_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1051_left.bind (run row27686Orientation.signs 32 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a561759783817321738073914387a184a1a681867164714031a621762198402130321043a7a6856175a9838573a27381732173a07380739753a3715371703176219840))).map Grid.toRows)
private def box27686_21_gram1052_run0 : Option (Grid 12) := box27686_21_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1052_run0_eq : (box27686_21_gram1051_left.bind (run row27686Orientation.signs 32 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a561759783817321738073914387a184a1a681867164714031a621762198402130321043a7a6856175a9838573a27381732173a07380739753a3715371703176219840)) = box27686_21_gram1052_run0 := by decide +kernel

private def box27686_21_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1052_run0.bind (run row27686Orientation.signs 24 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a56175))).map Grid.toRows)
private def box27686_21_gram1052_run32 : Option (Grid 12) := box27686_21_gram1052_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1052_run32_eq : (box27686_21_gram1052_run0.bind (run row27686Orientation.signs 24 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a56175)) = box27686_21_gram1052_run32 := by decide +kernel

private theorem box27686_21_gram1052_run : box27686_21_gram1051_left.bind (run row27686Orientation.signs 56 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a561759783817321738073914387a184a1a681867164714031a621762198402130321043a7a6856175a9838573a27381732173a07380739753a3715371703176219840) = box27686_21_gram1052_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a561759783817321738073914387a184a1a681867164714031a621762198402130321043a7a6856175a9838573a27381732173a07380739753a3715371703176219840 box27686_21_gram1052_run0_eq (box27686_21_gram1052_run32_eq)

def box27686_21_gram1052 : Tree 12 := .close 56 0xa681a641649086b960a996b898b664a561a56175a97497838173607287a1a6817681967186717621984096b861a561759783817321738073914387a184a1a681867164714031a621762198402130321043a7a6856175a9838573a27381732173a07380739753a3715371703176219840
private theorem box27686_21_gram1052_checked : box27686_21_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1051_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1052_run (by decide +kernel)

private def box27686_21_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1051_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b861a56175978321738073914387a184a1a6818671403176219840321043a7a68585738173217380738671a371))).map Grid.toRows)
private def box27686_21_gram1053_run0 : Option (Grid 12) := box27686_21_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1053_run0_eq : (box27686_21_gram1051_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b861a56175978321738073914387a184a1a6818671403176219840321043a7a68585738173217380738671a371)) = box27686_21_gram1053_run0 := by decide +kernel

private theorem box27686_21_gram1053_run : box27686_21_gram1051_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b861a56175978321738073914387a184a1a6818671403176219840321043a7a68585738173217380738671a371) = box27686_21_gram1053_run0 :=
  box27686_21_gram1053_run0_eq

def box27686_21_gram1053 : Tree 12 := .close 30 0x86b996b898b6967186717621984096b861a56175978321738073914387a184a1a6818671403176219840321043a7a68585738173217380738671a371
private theorem box27686_21_gram1053_checked : box27686_21_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1053_run (by decide +kernel)

def box27686_21_gram1051 : Tree 12 := .split 48 0x6175807387a184a176216175817387a1817387a1762161758173217387a17621321061758173217387a1405195417621321084a761a5817321735073a65376539143635287a154715371321043a752738173217387a175a154a1a471a3713210 3 7 (71398999615279) box27686_21_gram1052 box27686_21_gram1053
private theorem box27686_21_gram1051_checked : box27686_21_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1050_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1051_run box27686_21_gram1051_left_eq box27686_21_gram1051_right_eq box27686_21_gram1052_checked box27686_21_gram1053_checked

private def box27686_21_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1050_right.bind (run row27686Orientation.signs 32 0x6175817387a17621321084a761758173217387a19541762161a58173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_21_gram1054_run0 : Option (Grid 12) := box27686_21_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1054_run0_eq : (box27686_21_gram1050_right.bind (run row27686Orientation.signs 32 0x6175817387a17621321084a761758173217387a19541762161a58173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210)) = box27686_21_gram1054_run0 := by decide +kernel

private theorem box27686_21_gram1054_run : box27686_21_gram1050_right.bind (run row27686Orientation.signs 32 0x6175817387a17621321084a761758173217387a19541762161a58173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210) = box27686_21_gram1054_run0 :=
  box27686_21_gram1054_run0_eq

private def box27686_21_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1054_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1054_left : Option (Grid 12) := box27686_21_gram1054_leftRows.map Grid.ofRows
private theorem box27686_21_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1054_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1054_left := by decide +kernel

private def box27686_21_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1054_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1054_right : Option (Grid 12) := box27686_21_gram1054_rightRows.map Grid.ofRows
private theorem box27686_21_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1054_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1054_right := by decide +kernel

private def box27686_21_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1054_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175978381732173807387a184a186714031762198402130321043a7817321738073975387a184a1a37153717031))).map Grid.toRows)
private def box27686_21_gram1055_run0 : Option (Grid 12) := box27686_21_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1055_run0_eq : (box27686_21_gram1054_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175978381732173807387a184a186714031762198402130321043a7817321738073975387a184a1a37153717031)) = box27686_21_gram1055_run0 := by decide +kernel

private def box27686_21_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1055_run0.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_21_gram1055_run32 : Option (Grid 12) := box27686_21_gram1055_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1055_run32_eq : (box27686_21_gram1055_run0.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_21_gram1055_run32 := by decide +kernel

private theorem box27686_21_gram1055_run : box27686_21_gram1054_left.bind (run row27686Orientation.signs 35 0x70627681608186b996b898b66175967186717621984096b86175978381732173807387a184a186714031762198402130321043a7817321738073975387a184a1a37153717031) = box27686_21_gram1055_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x70627681608186b996b898b66175967186717621984096b86175978381732173807387a184a186714031762198402130321043a7817321738073975387a184a1a37153717031 box27686_21_gram1055_run0_eq (box27686_21_gram1055_run32_eq)

def box27686_21_gram1055 : Tree 12 := .close 35 0x70627681608186b996b898b66175967186717621984096b86175978381732173807387a184a186714031762198402130321043a7817321738073975387a184a1a37153717031
private theorem box27686_21_gram1055_checked : box27686_21_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1054_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1055_run (by decide +kernel)

private def box27686_21_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1054_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b8617597838173217380739753914387a184a18671403176219840321043a781732173807387a184a1a3717031))).map Grid.toRows)
private def box27686_21_gram1056_run0 : Option (Grid 12) := box27686_21_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1056_run0_eq : (box27686_21_gram1054_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b8617597838173217380739753914387a184a18671403176219840321043a781732173807387a184a1a3717031)) = box27686_21_gram1056_run0 := by decide +kernel

private theorem box27686_21_gram1056_run : box27686_21_gram1054_right.bind (run row27686Orientation.signs 30 0x86b996b898b6967186717621984096b8617597838173217380739753914387a184a18671403176219840321043a781732173807387a184a1a3717031) = box27686_21_gram1056_run0 :=
  box27686_21_gram1056_run0_eq

def box27686_21_gram1056 : Tree 12 := .close 30 0x86b996b898b6967186717621984096b8617597838173217380739753914387a184a18671403176219840321043a781732173807387a184a1a3717031
private theorem box27686_21_gram1056_checked : box27686_21_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1054_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1056_run (by decide +kernel)

def box27686_21_gram1054 : Tree 12 := .split 32 0x6175817387a17621321084a761758173217387a19541762161a58173a65376539143635287a153714031321043a752738173217387a175a154a1a471a3713210 3 7 (71398999615279) box27686_21_gram1055 box27686_21_gram1056
private theorem box27686_21_gram1054_checked : box27686_21_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1050_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1054_run box27686_21_gram1054_left_eq box27686_21_gram1054_right_eq box27686_21_gram1055_checked box27686_21_gram1056_checked

def box27686_21_gram1050 : Tree 12 := .split 11 0x21306320217360725371327087a375a1a37143717031 1 10 (104969822908416) box27686_21_gram1051 box27686_21_gram1054
private theorem box27686_21_gram1050_checked : box27686_21_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1042_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1050_run box27686_21_gram1050_left_eq box27686_21_gram1050_right_eq box27686_21_gram1051_checked box27686_21_gram1054_checked

def box27686_21_gram1042 : Tree 12 := .split 0 0x0 1 7 (-36381919437511) box27686_21_gram1043 box27686_21_gram1050
theorem box27686_21_gram1042_checked : box27686_21_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1041_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1042_run box27686_21_gram1042_left_eq box27686_21_gram1042_right_eq box27686_21_gram1043_checked box27686_21_gram1050_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
