module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1006_right.bind (run row27686Orientation.signs 8 0x21733270a273a07260725471a3717031))).map Grid.toRows)
private def box27686_18_gram1018_run0 : Option (Grid 12) := box27686_18_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1018_run0_eq : (box27686_18_gram1006_right.bind (run row27686Orientation.signs 8 0x21733270a273a07260725471a3717031)) = box27686_18_gram1018_run0 := by decide +kernel

private theorem box27686_18_gram1018_run : box27686_18_gram1006_right.bind (run row27686Orientation.signs 8 0x21733270a273a07260725471a3717031) = box27686_18_gram1018_run0 :=
  box27686_18_gram1018_run0_eq

private def box27686_18_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1018_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram1018_left : Option (Grid 12) := box27686_18_gram1018_leftRows.map Grid.ofRows
private theorem box27686_18_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1018_run0 0 0 1 10 (103808708221115) false = box27686_18_gram1018_left := by decide +kernel

private def box27686_18_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1018_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram1018_right : Option (Grid 12) := box27686_18_gram1018_rightRows.map Grid.ofRows
private theorem box27686_18_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1018_run0 0 0 1 10 (103808708221115) true = box27686_18_gram1018_right := by decide +kernel

private def box27686_18_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1018_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_18_gram1019_run0 : Option (Grid 12) := box27686_18_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1019_run0_eq : (box27686_18_gram1018_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_18_gram1019_run0 := by decide +kernel

private theorem box27686_18_gram1019_run : box27686_18_gram1018_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_18_gram1019_run0 :=
  box27686_18_gram1019_run0_eq

private def box27686_18_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1019_run0 0 0 3 7 (106072225824534) false).map Grid.toRows)
private def box27686_18_gram1019_left : Option (Grid 12) := box27686_18_gram1019_leftRows.map Grid.ofRows
private theorem box27686_18_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1019_run0 0 0 3 7 (106072225824534) false = box27686_18_gram1019_left := by decide +kernel

private def box27686_18_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1019_run0 0 0 3 7 (106072225824534) true).map Grid.toRows)
private def box27686_18_gram1019_right : Option (Grid 12) := box27686_18_gram1019_rightRows.map Grid.ofRows
private theorem box27686_18_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1019_run0 0 0 3 7 (106072225824534) true = box27686_18_gram1019_right := by decide +kernel

private def box27686_18_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1019_left.bind (run row27686Orientation.signs 10 0x84a08490405150a198306320a07380735073a371))).map Grid.toRows)
private def box27686_18_gram1020_run0 : Option (Grid 12) := box27686_18_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1020_run0_eq : (box27686_18_gram1019_left.bind (run row27686Orientation.signs 10 0x84a08490405150a198306320a07380735073a371)) = box27686_18_gram1020_run0 := by decide +kernel

private theorem box27686_18_gram1020_run : box27686_18_gram1019_left.bind (run row27686Orientation.signs 10 0x84a08490405150a198306320a07380735073a371) = box27686_18_gram1020_run0 :=
  box27686_18_gram1020_run0_eq

private def box27686_18_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1020_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram1020_left : Option (Grid 12) := box27686_18_gram1020_leftRows.map Grid.ofRows
private theorem box27686_18_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1020_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram1020_left := by decide +kernel

private def box27686_18_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1020_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram1020_right : Option (Grid 12) := box27686_18_gram1020_rightRows.map Grid.ofRows
private theorem box27686_18_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1020_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram1020_right := by decide +kernel

private def box27686_18_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1020_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653984391436352547153714371403184a032708640632043a732a787a35273a0738073765364536472a072607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_18_gram1021_run0 : Option (Grid 12) := box27686_18_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1021_run0_eq : (box27686_18_gram1020_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653984391436352547153714371403184a032708640632043a732a787a35273a0738073765364536472a072607287a175a184a1a4715471a3716371537143717031)) = box27686_18_gram1021_run0 := by decide +kernel

private def box27686_18_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1021_run0.bind (run row27686Orientation.signs 20 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653))).map Grid.toRows)
private def box27686_18_gram1021_run32 : Option (Grid 12) := box27686_18_gram1021_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1021_run32_eq : (box27686_18_gram1021_run0.bind (run row27686Orientation.signs 20 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653)) = box27686_18_gram1021_run32 := by decide +kernel

private theorem box27686_18_gram1021_run : box27686_18_gram1020_left.bind (run row27686Orientation.signs 52 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653984391436352547153714371403184a032708640632043a732a787a35273a0738073765364536472a072607287a175a184a1a4715471a3716371537143717031) = box27686_18_gram1021_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653984391436352547153714371403184a032708640632043a732a787a35273a0738073765364536472a072607287a175a184a1a4715471a3716371537143717031 box27686_18_gram1021_run0_eq (box27686_18_gram1021_run32_eq)

def box27686_18_gram1021 : Tree 12 := .close 52 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a653984391436352547153714371403184a032708640632043a732a787a35273a0738073765364536472a072607287a175a184a1a4715471a3716371537143717031
private theorem box27686_18_gram1021_checked : box27686_18_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1020_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1021_run (by decide +kernel)

private def box27686_18_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1020_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857395418621762182a0983061a521738073a653765391436352547153713270632032a787a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_18_gram1022_run0 : Option (Grid 12) := box27686_18_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1022_run0_eq : (box27686_18_gram1020_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857395418621762182a0983061a521738073a653765391436352547153713270632032a787a35273607275a1a371537143717031)) = box27686_18_gram1022_run0 := by decide +kernel

private def box27686_18_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1022_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_18_gram1022_run32 : Option (Grid 12) := box27686_18_gram1022_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1022_run32_eq : (box27686_18_gram1022_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_18_gram1022_run32 := by decide +kernel

private theorem box27686_18_gram1022_run : box27686_18_gram1020_right.bind (run row27686Orientation.signs 34 0x63b996b8b39898b69675867563759783857395418621762182a0983061a521738073a653765391436352547153713270632032a787a35273607275a1a371537143717031) = box27686_18_gram1022_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b69675867563759783857395418621762182a0983061a521738073a653765391436352547153713270632032a787a35273607275a1a371537143717031 box27686_18_gram1022_run0_eq (box27686_18_gram1022_run32_eq)

def box27686_18_gram1022 : Tree 12 := .close 34 0x63b996b8b39898b69675867563759783857395418621762182a0983061a521738073a653765391436352547153713270632032a787a35273607275a1a371537143717031
private theorem box27686_18_gram1022_checked : box27686_18_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1020_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1022_run (by decide +kernel)

def box27686_18_gram1020 : Tree 12 := .split 10 0x84a08490405150a198306320a07380735073a371 1 7 (-29066785530429) box27686_18_gram1021 box27686_18_gram1022
private theorem box27686_18_gram1020_checked : box27686_18_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1019_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1020_run box27686_18_gram1020_left_eq box27686_18_gram1020_right_eq box27686_18_gram1021_checked box27686_18_gram1022_checked

private def box27686_18_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1019_right.bind (run row27686Orientation.signs 19 0x84a0849021a7a27140512130632021a750a1a2713270213032a7a07380735073a072a3717031))).map Grid.toRows)
private def box27686_18_gram1023_run0 : Option (Grid 12) := box27686_18_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1023_run0_eq : (box27686_18_gram1019_right.bind (run row27686Orientation.signs 19 0x84a0849021a7a27140512130632021a750a1a2713270213032a7a07380735073a072a3717031)) = box27686_18_gram1023_run0 := by decide +kernel

private theorem box27686_18_gram1023_run : box27686_18_gram1019_right.bind (run row27686Orientation.signs 19 0x84a0849021a7a27140512130632021a750a1a2713270213032a7a07380735073a072a3717031) = box27686_18_gram1023_run0 :=
  box27686_18_gram1023_run0_eq

private def box27686_18_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1023_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram1023_left : Option (Grid 12) := box27686_18_gram1023_leftRows.map Grid.ofRows
private theorem box27686_18_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1023_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram1023_left := by decide +kernel

private def box27686_18_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1023_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram1023_right : Option (Grid 12) := box27686_18_gram1023_rightRows.map Grid.ofRows
private theorem box27686_18_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1023_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram1023_right := by decide +kernel

private def box27686_18_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1023_left.bind (run row27686Orientation.signs 32 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a1857153714371a27198a084a092a03270a9408640213043a732a721a75273a0738073765364536472a072607287a175a184a1a4715471a371637153714371a27197317031))).map Grid.toRows)
private def box27686_18_gram1024_run0 : Option (Grid 12) := box27686_18_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1024_run0_eq : (box27686_18_gram1023_left.bind (run row27686Orientation.signs 32 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a1857153714371a27198a084a092a03270a9408640213043a732a721a75273a0738073765364536472a072607287a175a184a1a4715471a371637153714371a27197317031)) = box27686_18_gram1024_run0 := by decide +kernel

private def box27686_18_gram1024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1024_run0.bind (run row27686Orientation.signs 19 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a185715371))).map Grid.toRows)
private def box27686_18_gram1024_run32 : Option (Grid 12) := box27686_18_gram1024_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1024_run32_eq : (box27686_18_gram1024_run0.bind (run row27686Orientation.signs 19 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a185715371)) = box27686_18_gram1024_run32 := by decide +kernel

private theorem box27686_18_gram1024_run : box27686_18_gram1023_left.bind (run row27686Orientation.signs 51 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a1857153714371a27198a084a092a03270a9408640213043a732a721a75273a0738073765364536472a072607287a175a184a1a4715471a371637153714371a27197317031) = box27686_18_gram1024_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a1857153714371a27198a084a092a03270a9408640213043a732a721a75273a0738073765364536472a072607287a175a184a1a4715471a371637153714371a27197317031 box27686_18_gram1024_run0_eq (box27686_18_gram1024_run32_eq)

def box27686_18_gram1024 : Tree 12 := .close 51 0x2186867561758541762182a08490213086b996b821a761a5a65398439672635252a1857153714371a27198a084a092a03270a9408640213043a732a721a75273a0738073765364536472a072607287a175a184a1a4715471a371637153714371a27197317031
private theorem box27686_18_gram1024_checked : box27686_18_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1023_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1024_run (by decide +kernel)

private def box27686_18_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1023_right.bind (run row27686Orientation.signs 32 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a65391439043635252a154715371a27152714051503198a084a03270a9402130321043a732a721a7a67587a3a983a07380739043a07275a15471a37153714371a2717031))).map Grid.toRows)
private def box27686_18_gram1025_run0 : Option (Grid 12) := box27686_18_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1025_run0_eq : (box27686_18_gram1023_right.bind (run row27686Orientation.signs 32 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a65391439043635252a154715371a27152714051503198a084a03270a9402130321043a732a721a7a67587a3a983a07380739043a07275a15471a37153714371a2717031)) = box27686_18_gram1025_run0 := by decide +kernel

private def box27686_18_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1025_run0.bind (run row27686Orientation.signs 18 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a6539143))).map Grid.toRows)
private def box27686_18_gram1025_run32 : Option (Grid 12) := box27686_18_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1025_run32_eq : (box27686_18_gram1025_run0.bind (run row27686Orientation.signs 18 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a6539143)) = box27686_18_gram1025_run32 := by decide +kernel

private theorem box27686_18_gram1025_run : box27686_18_gram1023_right.bind (run row27686Orientation.signs 50 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a65391439043635252a154715371a27152714051503198a084a03270a9402130321043a732a721a7a67587a3a983a07380739043a07275a15471a37153714371a2717031) = box27686_18_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a65391439043635252a154715371a27152714051503198a084a03270a9402130321043a732a721a7a67587a3a983a07380739043a07275a15471a37153714371a2717031 box27686_18_gram1025_run0_eq (box27686_18_gram1025_run32_eq)

def box27686_18_gram1025 : Tree 12 := .close 50 0x98b686a596759541a621762198402130321096b821a786a561a5978385738073a65391439043635252a154715371a27152714051503198a084a03270a9402130321043a732a721a7a67587a3a983a07380739043a07275a15471a37153714371a2717031
private theorem box27686_18_gram1025_checked : box27686_18_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1023_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1025_run (by decide +kernel)

def box27686_18_gram1023 : Tree 12 := .split 19 0x84a0849021a7a27140512130632021a750a1a2713270213032a7a07380735073a072a3717031 1 7 (-29066785530429) box27686_18_gram1024 box27686_18_gram1025
private theorem box27686_18_gram1023_checked : box27686_18_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1019_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1023_run box27686_18_gram1023_left_eq box27686_18_gram1023_right_eq box27686_18_gram1024_checked box27686_18_gram1025_checked

def box27686_18_gram1019 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (106072225824534) box27686_18_gram1020 box27686_18_gram1023
private theorem box27686_18_gram1019_checked : box27686_18_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1019_run box27686_18_gram1019_left_eq box27686_18_gram1019_right_eq box27686_18_gram1020_checked box27686_18_gram1023_checked

private def box27686_18_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1018_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a7507391435371a2719830213043a732a721a7a073807387a175a154a150a1a471a371a271))).map Grid.toRows)
private def box27686_18_gram1026_run0 : Option (Grid 12) := box27686_18_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1026_run0_eq : (box27686_18_gram1018_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a7507391435371a2719830213043a732a721a7a073807387a175a154a150a1a471a371a271)) = box27686_18_gram1026_run0 := by decide +kernel

private def box27686_18_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1026_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a271))).map Grid.toRows)
private def box27686_18_gram1026_run32 : Option (Grid 12) := box27686_18_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1026_run32_eq : (box27686_18_gram1026_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a271)) = box27686_18_gram1026_run32 := by decide +kernel

private def box27686_18_gram1026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1026_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758273))).map Grid.toRows)
private def box27686_18_gram1026_run64 : Option (Grid 12) := box27686_18_gram1026_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1026_run64_eq : (box27686_18_gram1026_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758273)) = box27686_18_gram1026_run64 := by decide +kernel

private theorem box27686_18_gram1026_run : box27686_18_gram1018_right.bind (run row27686Orientation.signs 71 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a7507391435371a2719830213043a732a721a7a073807387a175a154a150a1a471a371a271) = box27686_18_gram1026_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a7507391435371a2719830213043a732a721a7a073807387a175a154a150a1a471a371a271 box27686_18_gram1026_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a271 box27686_18_gram1026_run32_eq (box27686_18_gram1026_run64_eq))

def box27686_18_gram1026 : Tree 12 := .close 71 0x826186b996b898b69675617582738671762121a761a5a271a62161a5a6212130321021a761a5a271a62121306120321021a7a2712130321021a7a2712130321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a7507391435371a2719830213043a732a721a7a073807387a175a154a150a1a471a371a271
private theorem box27686_18_gram1026_checked : box27686_18_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1018_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1026_run (by decide +kernel)

def box27686_18_gram1018 : Tree 12 := .split 8 0x21733270a273a07260725471a3717031 1 10 (103808708221115) box27686_18_gram1019 box27686_18_gram1026
theorem box27686_18_gram1018_checked : box27686_18_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1006_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1018_run box27686_18_gram1018_left_eq box27686_18_gram1018_right_eq box27686_18_gram1019_checked box27686_18_gram1026_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
