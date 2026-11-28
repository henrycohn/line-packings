module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1384_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371))).map Grid.toRows)
private def box27686_20_gram1385_run0 : Option (Grid 12) := box27686_20_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1385_run0_eq : (box27686_20_gram1384_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371)) = box27686_20_gram1385_run0 := by decide +kernel

private theorem box27686_20_gram1385_run : box27686_20_gram1384_left.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371) = box27686_20_gram1385_run0 :=
  box27686_20_gram1385_run0_eq

private def box27686_20_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram1385_left : Option (Grid 12) := box27686_20_gram1385_leftRows.map Grid.ofRows
private theorem box27686_20_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1385_left := by decide +kernel

private def box27686_20_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram1385_right : Option (Grid 12) := box27686_20_gram1385_rightRows.map Grid.ofRows
private theorem box27686_20_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1385_right := by decide +kernel

private theorem box27686_20_gram1386_run : box27686_20_gram1385_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1385_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1385_left

private def box27686_20_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_left 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1386_left : Option (Grid 12) := box27686_20_gram1386_leftRows.map Grid.ofRows
private theorem box27686_20_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_left 0 0 1 7 (-58767201607449) false = box27686_20_gram1386_left := by decide +kernel

private def box27686_20_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_left 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1386_right : Option (Grid 12) := box27686_20_gram1386_rightRows.map Grid.ofRows
private theorem box27686_20_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_left 0 0 1 7 (-58767201607449) true = box27686_20_gram1386_right := by decide +kernel

private def box27686_20_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1386_left.bind (run row27686Orientation.signs 12 0x97315031914021736372537140313270914375a143717031))).map Grid.toRows)
private def box27686_20_gram1387_run0 : Option (Grid 12) := box27686_20_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1387_run0_eq : (box27686_20_gram1386_left.bind (run row27686Orientation.signs 12 0x97315031914021736372537140313270914375a143717031)) = box27686_20_gram1387_run0 := by decide +kernel

private theorem box27686_20_gram1387_run : box27686_20_gram1386_left.bind (run row27686Orientation.signs 12 0x97315031914021736372537140313270914375a143717031) = box27686_20_gram1387_run0 :=
  box27686_20_gram1387_run0_eq

private def box27686_20_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1387_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1387_left : Option (Grid 12) := box27686_20_gram1387_leftRows.map Grid.ofRows
private theorem box27686_20_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1387_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1387_left := by decide +kernel

private def box27686_20_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1387_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1387_right : Option (Grid 12) := box27686_20_gram1387_rightRows.map Grid.ofRows
private theorem box27686_20_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1387_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1387_right := by decide +kernel

private def box27686_20_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1387_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073a65363528471a051705150313270a940984087a38493a98352738173a0738073847153717051a3415041984084a787a380a3a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1388_run0 : Option (Grid 12) := box27686_20_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1388_run0_eq : (box27686_20_gram1387_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073a65363528471a051705150313270a940984087a38493a98352738173a0738073847153717051a3415041984084a787a380a3a073807387a175a154a1a471a371)) = box27686_20_gram1388_run0 := by decide +kernel

private def box27686_20_gram1388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1388_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073))).map Grid.toRows)
private def box27686_20_gram1388_run32 : Option (Grid 12) := box27686_20_gram1388_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1388_run32_eq : (box27686_20_gram1388_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073)) = box27686_20_gram1388_run32 := by decide +kernel

private def box27686_20_gram1388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1388_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967186217621984096b861a59174819397838273))).map Grid.toRows)
private def box27686_20_gram1388_run64 : Option (Grid 12) := box27686_20_gram1388_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1388_run64_eq : (box27686_20_gram1388_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967186217621984096b861a59174819397838273)) = box27686_20_gram1388_run64 := by decide +kernel

private theorem box27686_20_gram1388_run : box27686_20_gram1387_left.bind (run row27686Orientation.signs 78 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073a65363528471a051705150313270a940984087a38493a98352738173a0738073847153717051a3415041984084a787a380a3a073807387a175a154a1a471a371) = box27686_20_gram1388_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073a65363528471a051705150313270a940984087a38493a98352738173a0738073847153717051a3415041984084a787a380a3a073807387a175a154a1a471a371 box27686_20_gram1388_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073 box27686_20_gram1388_run32_eq (box27686_20_gram1388_run64_eq))

def box27686_20_gram1388 : Tree 12 := .close 78 0x63b996b8b39898b6967186217621984096b861a5917481939783827380737692635287a184a18741a621862196b861a598a392a381939783a2738273527321738741a621862192a03270a940974061a598a38193a27382732173a073a65363528471a051705150313270a940984087a38493a98352738173a0738073847153717051a3415041984084a787a380a3a073807387a175a154a1a471a371
private theorem box27686_20_gram1388_checked : box27686_20_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1387_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1388_run (by decide +kernel)

private def box27686_20_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1387_right.bind (run row27686Orientation.signs 32 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a621984061a580738471a62161a5a62161a5a62161a58493a621984061a587a3a2738273a653635284715371a34184a787a380a35273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_20_gram1389_run0 : Option (Grid 12) := box27686_20_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1389_run0_eq : (box27686_20_gram1387_right.bind (run row27686Orientation.signs 32 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a621984061a580738471a62161a5a62161a5a62161a58493a621984061a587a3a2738273a653635284715371a34184a787a380a35273a073807387a175a182a1a471a371)) = box27686_20_gram1389_run0 := by decide +kernel

private def box27686_20_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1389_run0.bind (run row27686Orientation.signs 29 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a6219840))).map Grid.toRows)
private def box27686_20_gram1389_run32 : Option (Grid 12) := box27686_20_gram1389_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1389_run32_eq : (box27686_20_gram1389_run0.bind (run row27686Orientation.signs 29 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a6219840)) = box27686_20_gram1389_run32 := by decide +kernel

private theorem box27686_20_gram1389_run : box27686_20_gram1387_right.bind (run row27686Orientation.signs 61 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a621984061a580738471a62161a5a62161a5a62161a58493a621984061a587a3a2738273a653635284715371a34184a787a380a35273a073807387a175a182a1a471a371) = box27686_20_gram1389_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a621984061a580738471a62161a5a62161a5a62161a58493a621984061a587a3a2738273a653635284715371a34184a787a380a35273a073807387a175a182a1a471a371 box27686_20_gram1389_run0_eq (box27686_20_gram1389_run32_eq)

private def box27686_20_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1389_run32 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1389_left : Option (Grid 12) := box27686_20_gram1389_leftRows.map Grid.ofRows
private theorem box27686_20_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1389_run32 0 0 3 7 (47287139656823) false = box27686_20_gram1389_left := by decide +kernel

private def box27686_20_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1389_run32 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1389_right : Option (Grid 12) := box27686_20_gram1389_rightRows.map Grid.ofRows
private theorem box27686_20_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1389_run32 0 0 3 7 (47287139656823) true = box27686_20_gram1389_right := by decide +kernel

private def box27686_20_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1389_left.bind (run row27686Orientation.signs 16 0x409884a798b687a380a3a0738073a38287329671a37182619731703186213270))).map Grid.toRows)
private def box27686_20_gram1390_run0 : Option (Grid 12) := box27686_20_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1390_run0_eq : (box27686_20_gram1389_left.bind (run row27686Orientation.signs 16 0x409884a798b687a380a3a0738073a38287329671a37182619731703186213270)) = box27686_20_gram1390_run0 := by decide +kernel

private theorem box27686_20_gram1390_run : box27686_20_gram1389_left.bind (run row27686Orientation.signs 16 0x409884a798b687a380a3a0738073a38287329671a37182619731703186213270) = box27686_20_gram1390_run0 :=
  box27686_20_gram1390_run0_eq

def box27686_20_gram1390 : Tree 12 := .close 16 0x409884a798b687a380a3a0738073a38287329671a37182619731703186213270
private theorem box27686_20_gram1390_checked : box27686_20_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1389_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1390_run (by decide +kernel)

private def box27686_20_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1389_right.bind (run row27686Orientation.signs 13 0x409884a798b687a380a3a073a38287329671a371826197318621))).map Grid.toRows)
private def box27686_20_gram1391_run0 : Option (Grid 12) := box27686_20_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1391_run0_eq : (box27686_20_gram1389_right.bind (run row27686Orientation.signs 13 0x409884a798b687a380a3a073a38287329671a371826197318621)) = box27686_20_gram1391_run0 := by decide +kernel

private theorem box27686_20_gram1391_run : box27686_20_gram1389_right.bind (run row27686Orientation.signs 13 0x409884a798b687a380a3a073a38287329671a371826197318621) = box27686_20_gram1391_run0 :=
  box27686_20_gram1391_run0_eq

def box27686_20_gram1391 : Tree 12 := .close 13 0x409884a798b687a380a3a073a38287329671a371826197318621
private theorem box27686_20_gram1391_checked : box27686_20_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1389_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1391_run (by decide +kernel)

def box27686_20_gram1389 : Tree 12 := .split 61 0x86b996b898b6819382618621984086b996b861a596718471a6218621762161a5819376a2a621984061a5a62161a58471a62161a58193a621984061a580738471a62161a5a62161a5a62161a58493a621984061a587a3a2738273a653635284715371a34184a787a380a35273a073807387a175a182a1a471a371 3 7 (47287139656823) box27686_20_gram1390 box27686_20_gram1391
private theorem box27686_20_gram1389_checked : box27686_20_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1387_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1389_run box27686_20_gram1389_left_eq box27686_20_gram1389_right_eq box27686_20_gram1390_checked box27686_20_gram1391_checked

def box27686_20_gram1387 : Tree 12 := .split 12 0x97315031914021736372537140313270914375a143717031 1 10 (127298699148774) box27686_20_gram1388 box27686_20_gram1389
private theorem box27686_20_gram1387_checked : box27686_20_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1386_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1387_run box27686_20_gram1387_left_eq box27686_20_gram1387_right_eq box27686_20_gram1388_checked box27686_20_gram1389_checked

private def box27686_20_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1386_right.bind (run row27686Orientation.signs 17 0x2173321021733210217391403210217363725371973140313270914375a143717031))).map Grid.toRows)
private def box27686_20_gram1392_run0 : Option (Grid 12) := box27686_20_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1392_run0_eq : (box27686_20_gram1386_right.bind (run row27686Orientation.signs 17 0x2173321021733210217391403210217363725371973140313270914375a143717031)) = box27686_20_gram1392_run0 := by decide +kernel

private theorem box27686_20_gram1392_run : box27686_20_gram1386_right.bind (run row27686Orientation.signs 17 0x2173321021733210217391403210217363725371973140313270914375a143717031) = box27686_20_gram1392_run0 :=
  box27686_20_gram1392_run0_eq

private def box27686_20_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1392_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1392_left : Option (Grid 12) := box27686_20_gram1392_leftRows.map Grid.ofRows
private theorem box27686_20_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1392_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1392_left := by decide +kernel

private def box27686_20_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1392_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1392_right : Option (Grid 12) := box27686_20_gram1392_rightRows.map Grid.ofRows
private theorem box27686_20_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1392_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1392_right := by decide +kernel

private def box27686_20_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1392_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783a273827381732173a07387a18471a0515031a6219840321061a5a2738173217380735073a653765363525371321084a787a35273217387a175a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram1393_run0 : Option (Grid 12) := box27686_20_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1393_run0_eq : (box27686_20_gram1392_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783a273827381732173a07387a18471a0515031a6219840321061a5a2738173217380735073a653765363525371321084a787a35273217387a175a1a471a3713210)) = box27686_20_gram1393_run0 := by decide +kernel

private def box27686_20_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1393_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783))).map Grid.toRows)
private def box27686_20_gram1393_run32 : Option (Grid 12) := box27686_20_gram1393_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1393_run32_eq : (box27686_20_gram1393_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783)) = box27686_20_gram1393_run32 := by decide +kernel

private theorem box27686_20_gram1393_run : box27686_20_gram1392_left.bind (run row27686Orientation.signs 62 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783a273827381732173a07387a18471a0515031a6219840321061a5a2738173217380735073a653765363525371321084a787a35273217387a175a1a471a3713210) = box27686_20_gram1393_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783a273827381732173a07387a18471a0515031a6219840321061a5a2738173217380735073a653765363525371321084a787a35273217387a175a1a471a3713210 box27686_20_gram1393_run0_eq (box27686_20_gram1393_run32_eq)

def box27686_20_gram1393 : Tree 12 := .close 62 0x63b8b39898b698a3a983a382967182618621984086b996b898b66175967184718621762196b861a58273a6218621a9409840321061a58493a9839783a273827381732173a07387a18471a0515031a6219840321061a5a2738173217380735073a653765363525371321084a787a35273217387a175a1a471a3713210
private theorem box27686_20_gram1393_checked : box27686_20_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1392_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1393_run (by decide +kernel)

private def box27686_20_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1392_right.bind (run row27686Orientation.signs 32 0x617582a176216175217376213270984061758073a051705176215073705184a761a5507387a170515031a621914061a581735073a653765391439043635253717051403143a7a67587a3a2735273507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1394_run0 : Option (Grid 12) := box27686_20_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1394_run0_eq : (box27686_20_gram1392_right.bind (run row27686Orientation.signs 32 0x617582a176216175217376213270984061758073a051705176215073705184a761a5507387a170515031a621914061a581735073a653765391439043635253717051403143a7a67587a3a2735273507387a175a1a471a371)) = box27686_20_gram1394_run0 := by decide +kernel

private def box27686_20_gram1394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1394_run0.bind (run row27686Orientation.signs 12 0x617582a176216175217376213270984061758073a0517051))).map Grid.toRows)
private def box27686_20_gram1394_run32 : Option (Grid 12) := box27686_20_gram1394_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1394_run32_eq : (box27686_20_gram1394_run0.bind (run row27686Orientation.signs 12 0x617582a176216175217376213270984061758073a0517051)) = box27686_20_gram1394_run32 := by decide +kernel

private theorem box27686_20_gram1394_run : box27686_20_gram1392_right.bind (run row27686Orientation.signs 44 0x617582a176216175217376213270984061758073a051705176215073705184a761a5507387a170515031a621914061a581735073a653765391439043635253717051403143a7a67587a3a2735273507387a175a1a471a371) = box27686_20_gram1394_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x617582a176216175217376213270984061758073a051705176215073705184a761a5507387a170515031a621914061a581735073a653765391439043635253717051403143a7a67587a3a2735273507387a175a1a471a371 box27686_20_gram1394_run0_eq (box27686_20_gram1394_run32_eq)

private def box27686_20_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1394_run32 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1394_left : Option (Grid 12) := box27686_20_gram1394_leftRows.map Grid.ofRows
private theorem box27686_20_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1394_run32 0 0 3 7 (47287139656823) false = box27686_20_gram1394_left := by decide +kernel

private def box27686_20_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1394_run32 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1394_right : Option (Grid 12) := box27686_20_gram1394_rightRows.map Grid.ofRows
private theorem box27686_20_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1394_run32 0 0 3 7 (47287139656823) true = box27686_20_gram1394_right := by decide +kernel

private def box27686_20_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1394_left.bind (run row27686Orientation.signs 30 0x826186b996b898b661a58273817396719731a621862176219840321086b984a787a382a38493a2738273817321738073914390439671a37143713270))).map Grid.toRows)
private def box27686_20_gram1395_run0 : Option (Grid 12) := box27686_20_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1395_run0_eq : (box27686_20_gram1394_left.bind (run row27686Orientation.signs 30 0x826186b996b898b661a58273817396719731a621862176219840321086b984a787a382a38493a2738273817321738073914390439671a37143713270)) = box27686_20_gram1395_run0 := by decide +kernel

private theorem box27686_20_gram1395_run : box27686_20_gram1394_left.bind (run row27686Orientation.signs 30 0x826186b996b898b661a58273817396719731a621862176219840321086b984a787a382a38493a2738273817321738073914390439671a37143713270) = box27686_20_gram1395_run0 :=
  box27686_20_gram1395_run0_eq

def box27686_20_gram1395 : Tree 12 := .close 30 0x826186b996b898b661a58273817396719731a621862176219840321086b984a787a382a38493a2738273817321738073914390439671a37143713270
private theorem box27686_20_gram1395_checked : box27686_20_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1394_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1395_run (by decide +kernel)

private def box27686_20_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1394_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a58493a07380739043605296718471647170519731403186217621a9409840914086b984a743a787a382a38493a2738273527381732173a07380735073914390439671a37153714371973170313270))).map Grid.toRows)
private def box27686_20_gram1396_run0 : Option (Grid 12) := box27686_20_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1396_run0_eq : (box27686_20_gram1394_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a58493a07380739043605296718471647170519731403186217621a9409840914086b984a743a787a382a38493a2738273527381732173a07380735073914390439671a37153714371973170313270)) = box27686_20_gram1396_run0 := by decide +kernel

private def box27686_20_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1396_run0.bind (run row27686Orientation.signs 14 0x6490648086b960a996b898b664a58493a07380739043605296718471))).map Grid.toRows)
private def box27686_20_gram1396_run32 : Option (Grid 12) := box27686_20_gram1396_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1396_run32_eq : (box27686_20_gram1396_run0.bind (run row27686Orientation.signs 14 0x6490648086b960a996b898b664a58493a07380739043605296718471)) = box27686_20_gram1396_run32 := by decide +kernel

private theorem box27686_20_gram1396_run : box27686_20_gram1394_right.bind (run row27686Orientation.signs 46 0x6490648086b960a996b898b664a58493a07380739043605296718471647170519731403186217621a9409840914086b984a743a787a382a38493a2738273527381732173a07380735073914390439671a37153714371973170313270) = box27686_20_gram1396_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x6490648086b960a996b898b664a58493a07380739043605296718471647170519731403186217621a9409840914086b984a743a787a382a38493a2738273527381732173a07380735073914390439671a37153714371973170313270 box27686_20_gram1396_run0_eq (box27686_20_gram1396_run32_eq)

def box27686_20_gram1396 : Tree 12 := .close 46 0x6490648086b960a996b898b664a58493a07380739043605296718471647170519731403186217621a9409840914086b984a743a787a382a38493a2738273527381732173a07380735073914390439671a37153714371973170313270
private theorem box27686_20_gram1396_checked : box27686_20_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1394_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1396_run (by decide +kernel)

def box27686_20_gram1394 : Tree 12 := .split 44 0x617582a176216175217376213270984061758073a051705176215073705184a761a5507387a170515031a621914061a581735073a653765391439043635253717051403143a7a67587a3a2735273507387a175a1a471a371 3 7 (47287139656823) box27686_20_gram1395 box27686_20_gram1396
private theorem box27686_20_gram1394_checked : box27686_20_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1392_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1394_run box27686_20_gram1394_left_eq box27686_20_gram1394_right_eq box27686_20_gram1395_checked box27686_20_gram1396_checked

def box27686_20_gram1392 : Tree 12 := .split 17 0x2173321021733210217391403210217363725371973140313270914375a143717031 1 10 (127298699148774) box27686_20_gram1393 box27686_20_gram1394
private theorem box27686_20_gram1392_checked : box27686_20_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1386_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1392_run box27686_20_gram1392_left_eq box27686_20_gram1392_right_eq box27686_20_gram1393_checked box27686_20_gram1394_checked

def box27686_20_gram1386 : Tree 12 := .split 0 0x0 1 7 (-58767201607449) box27686_20_gram1387 box27686_20_gram1392
private theorem box27686_20_gram1386_checked : box27686_20_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1385_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1386_run box27686_20_gram1386_left_eq box27686_20_gram1386_right_eq box27686_20_gram1387_checked box27686_20_gram1392_checked

private theorem box27686_20_gram1397_run : box27686_20_gram1385_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1385_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1385_right

private def box27686_20_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_right 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1397_left : Option (Grid 12) := box27686_20_gram1397_leftRows.map Grid.ofRows
private theorem box27686_20_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_right 0 0 1 7 (-58767201607449) false = box27686_20_gram1397_left := by decide +kernel

private def box27686_20_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1385_right 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1397_right : Option (Grid 12) := box27686_20_gram1397_rightRows.map Grid.ofRows
private theorem box27686_20_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1385_right 0 0 1 7 (-58767201607449) true = box27686_20_gram1397_right := by decide +kernel

private def box27686_20_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1397_left.bind (run row27686Orientation.signs 12 0x914084936372987197414031327087a39143a37143717031))).map Grid.toRows)
private def box27686_20_gram1398_run0 : Option (Grid 12) := box27686_20_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1398_run0_eq : (box27686_20_gram1397_left.bind (run row27686Orientation.signs 12 0x914084936372987197414031327087a39143a37143717031)) = box27686_20_gram1398_run0 := by decide +kernel

private theorem box27686_20_gram1398_run : box27686_20_gram1397_left.bind (run row27686Orientation.signs 12 0x914084936372987197414031327087a39143a37143717031) = box27686_20_gram1398_run0 :=
  box27686_20_gram1398_run0_eq

private def box27686_20_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1398_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1398_left : Option (Grid 12) := box27686_20_gram1398_leftRows.map Grid.ofRows
private theorem box27686_20_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1398_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1398_left := by decide +kernel

private def box27686_20_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1398_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1398_right : Option (Grid 12) := box27686_20_gram1398_rightRows.map Grid.ofRows
private theorem box27686_20_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1398_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1398_right := by decide +kernel

private def box27686_20_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1398_left.bind (run row27686Orientation.signs 32 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a6536352917498a39783a2735273217387a13270a9408193a05170518741503198408493a98380736372847153715041984084a787a380a3a0738073765387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1399_run0 : Option (Grid 12) := box27686_20_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1399_run0_eq : (box27686_20_gram1398_left.bind (run row27686Orientation.signs 32 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a6536352917498a39783a2735273217387a13270a9408193a05170518741503198408493a98380736372847153715041984084a787a380a3a0738073765387a175a1a471a371)) = box27686_20_gram1399_run0 := by decide +kernel

private def box27686_20_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1399_run0.bind (run row27686Orientation.signs 32 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a65363529174))).map Grid.toRows)
private def box27686_20_gram1399_run32 : Option (Grid 12) := box27686_20_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1399_run32_eq : (box27686_20_gram1399_run0.bind (run row27686Orientation.signs 32 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a65363529174)) = box27686_20_gram1399_run32 := by decide +kernel

private def box27686_20_gram1399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1399_run32.bind (run row27686Orientation.signs 19 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b398917481939783))).map Grid.toRows)
private def box27686_20_gram1399_run64 : Option (Grid 12) := box27686_20_gram1399_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1399_run64_eq : (box27686_20_gram1399_run32.bind (run row27686Orientation.signs 19 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b398917481939783)) = box27686_20_gram1399_run64 := by decide +kernel

private theorem box27686_20_gram1399_run : box27686_20_gram1398_left.bind (run row27686Orientation.signs 83 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a6536352917498a39783a2735273217387a13270a9408193a05170518741503198408493a98380736372847153715041984084a787a380a3a0738073765387a175a1a471a371) = box27686_20_gram1399_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a6536352917498a39783a2735273217387a13270a9408193a05170518741503198408493a98380736372847153715041984084a787a380a3a0738073765387a175a1a471a371 box27686_20_gram1399_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a65363529174 box27686_20_gram1399_run32_eq (box27686_20_gram1399_run64_eq))

def box27686_20_gram1399 : Tree 12 := .close 83 0x826186b996b8619786756175763287a185a1967185719731984063b996b8b39891748193978382738073769287a1874197319031862192a0984096b8819382739173807384718741903186219840917497838273807387a184a161a581939173a6536352917498a39783a2735273217387a13270a9408193a05170518741503198408493a98380736372847153715041984084a787a380a3a0738073765387a175a1a471a371
private theorem box27686_20_gram1399_checked : box27686_20_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1398_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1399_run (by decide +kernel)

private def box27686_20_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1398_right.bind (run row27686Orientation.signs 8 0x84a787a38073507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1400_run0 : Option (Grid 12) := box27686_20_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1400_run0_eq : (box27686_20_gram1398_right.bind (run row27686Orientation.signs 8 0x84a787a38073507387a175a1a471a371)) = box27686_20_gram1400_run0 := by decide +kernel

private theorem box27686_20_gram1400_run : box27686_20_gram1398_right.bind (run row27686Orientation.signs 8 0x84a787a38073507387a175a1a471a371) = box27686_20_gram1400_run0 :=
  box27686_20_gram1400_run0_eq

private def box27686_20_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1400_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1400_left : Option (Grid 12) := box27686_20_gram1400_leftRows.map Grid.ofRows
private theorem box27686_20_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1400_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1400_left := by decide +kernel

private def box27686_20_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1400_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1400_right : Option (Grid 12) := box27686_20_gram1400_rightRows.map Grid.ofRows
private theorem box27686_20_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1400_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1400_right := by decide +kernel

private def box27686_20_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1400_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a58493819397839873a273827321738073a6537653984391439043635282a18471a0515031403132709840974043a787a38493a98352732173a37153714371703132709840))).map Grid.toRows)
private def box27686_20_gram1401_run0 : Option (Grid 12) := box27686_20_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1401_run0_eq : (box27686_20_gram1400_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a58493819397839873a273827321738073a6537653984391439043635282a18471a0515031403132709840974043a787a38493a98352732173a37153714371703132709840)) = box27686_20_gram1401_run0 := by decide +kernel

private def box27686_20_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1401_run0.bind (run row27686Orientation.signs 19 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a584938193))).map Grid.toRows)
private def box27686_20_gram1401_run32 : Option (Grid 12) := box27686_20_gram1401_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1401_run32_eq : (box27686_20_gram1401_run0.bind (run row27686Orientation.signs 19 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a584938193)) = box27686_20_gram1401_run32 := by decide +kernel

private theorem box27686_20_gram1401_run : box27686_20_gram1400_left.bind (run row27686Orientation.signs 51 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a58493819397839873a273827321738073a6537653984391439043635282a18471a0515031403132709840974043a787a38493a98352732173a37153714371703132709840) = box27686_20_gram1401_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a58493819397839873a273827321738073a6537653984391439043635282a18471a0515031403132709840974043a787a38493a98352732173a37153714371703132709840 box27686_20_gram1401_run0_eq (box27686_20_gram1401_run32_eq)

def box27686_20_gram1401 : Tree 12 := .close 51 0x71a3a382826186b996b896a561a5819396719571a6218621a94098409740914061a58493819397839873a273827321738073a6537653984391439043635282a18471a0515031403132709840974043a787a38493a98352732173a37153714371703132709840
private theorem box27686_20_gram1401_checked : box27686_20_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1401_run (by decide +kernel)

private def box27686_20_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1400_right.bind (run row27686Orientation.signs 32 0x98b696718621762196b861a58193a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984043a787a384935273a3715371703132709840))).map Grid.toRows)
private def box27686_20_gram1402_run0 : Option (Grid 12) := box27686_20_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1402_run0_eq : (box27686_20_gram1400_right.bind (run row27686Orientation.signs 32 0x98b696718621762196b861a58193a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984043a787a384935273a3715371703132709840)) = box27686_20_gram1402_run0 := by decide +kernel

private def box27686_20_gram1402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1402_run0.bind (run row27686Orientation.signs 7 0x98b696718621762196b861a58193))).map Grid.toRows)
private def box27686_20_gram1402_run32 : Option (Grid 12) := box27686_20_gram1402_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1402_run32_eq : (box27686_20_gram1402_run0.bind (run row27686Orientation.signs 7 0x98b696718621762196b861a58193)) = box27686_20_gram1402_run32 := by decide +kernel

private theorem box27686_20_gram1402_run : box27686_20_gram1400_right.bind (run row27686Orientation.signs 39 0x98b696718621762196b861a58193a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984043a787a384935273a3715371703132709840) = box27686_20_gram1402_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762196b861a58193a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984043a787a384935273a3715371703132709840 box27686_20_gram1402_run0_eq (box27686_20_gram1402_run32_eq)

def box27686_20_gram1402 : Tree 12 := .close 39 0x98b696718621762196b861a58193a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984043a787a384935273a3715371703132709840
private theorem box27686_20_gram1402_checked : box27686_20_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1400_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1402_run (by decide +kernel)

def box27686_20_gram1400 : Tree 12 := .split 8 0x84a787a38073507387a175a1a471a371 3 7 (59167126360859) box27686_20_gram1401 box27686_20_gram1402
private theorem box27686_20_gram1400_checked : box27686_20_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1398_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1400_run box27686_20_gram1400_left_eq box27686_20_gram1400_right_eq box27686_20_gram1401_checked box27686_20_gram1402_checked

def box27686_20_gram1398 : Tree 12 := .split 12 0x914084936372987197414031327087a39143a37143717031 1 10 (127298699148774) box27686_20_gram1399 box27686_20_gram1400
private theorem box27686_20_gram1398_checked : box27686_20_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1397_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1398_run box27686_20_gram1398_left_eq box27686_20_gram1398_right_eq box27686_20_gram1399_checked box27686_20_gram1400_checked

private def box27686_20_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1397_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031))).map Grid.toRows)
private def box27686_20_gram1403_run0 : Option (Grid 12) := box27686_20_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1403_run0_eq : (box27686_20_gram1397_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031)) = box27686_20_gram1403_run0 := by decide +kernel

private theorem box27686_20_gram1403_run : box27686_20_gram1397_right.bind (run row27686Orientation.signs 8 0x5031217363725371327075a143717031) = box27686_20_gram1403_run0 :=
  box27686_20_gram1403_run0_eq

private def box27686_20_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1403_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1403_left : Option (Grid 12) := box27686_20_gram1403_leftRows.map Grid.ofRows
private theorem box27686_20_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1403_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1403_left := by decide +kernel

private def box27686_20_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1403_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1403_right : Option (Grid 12) := box27686_20_gram1403_rightRows.map Grid.ofRows
private theorem box27686_20_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1403_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1403_right := by decide +kernel

private def box27686_20_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1403_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073a621327084a761a5849397832173a6537653635287a1705197315031327098409140527381738073914353717051403184a787a3a273507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1404_run0 : Option (Grid 12) := box27686_20_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1404_run0_eq : (box27686_20_gram1403_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073a621327084a761a5849397832173a6537653635287a1705197315031327098409140527381738073914353717051403184a787a3a273507387a175a1a471a371)) = box27686_20_gram1404_run0 := by decide +kernel

private def box27686_20_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1404_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073))).map Grid.toRows)
private def box27686_20_gram1404_run32 : Option (Grid 12) := box27686_20_gram1404_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1404_run32_eq : (box27686_20_gram1404_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073)) = box27686_20_gram1404_run32 := by decide +kernel

private theorem box27686_20_gram1404_run : box27686_20_gram1403_left.bind (run row27686Orientation.signs 61 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073a621327084a761a5849397832173a6537653635287a1705197315031327098409140527381738073914353717051403184a787a3a273507387a175a1a471a371) = box27686_20_gram1404_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073a621327084a761a5849397832173a6537653635287a1705197315031327098409140527381738073914353717051403184a787a3a273507387a175a1a471a371 box27686_20_gram1404_run0_eq (box27686_20_gram1404_run32_eq)

def box27686_20_gram1404 : Tree 12 := .close 61 0x70627681608186b996b898b6617596718621762186b996b8617596718621762161a582738173a62161a5a62161a5a621984061a5a27321738073a621327084a761a5849397832173a6537653635287a1705197315031327098409140527381738073914353717051403184a787a3a273507387a175a1a471a371
private theorem box27686_20_gram1404_checked : box27686_20_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1404_run (by decide +kernel)

private def box27686_20_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1403_right.bind (run row27686Orientation.signs 32 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273827381732173705197315031a6213270914061a58493a6537653914390436352537170514031984084a743a787a380a3a2735273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1405_run0 : Option (Grid 12) := box27686_20_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1405_run0_eq : (box27686_20_gram1403_right.bind (run row27686Orientation.signs 32 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273827381732173705197315031a6213270914061a58493a6537653914390436352537170514031984084a743a787a380a3a2735273a073507387a175a1a471a371)) = box27686_20_gram1405_run0 := by decide +kernel

private def box27686_20_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1405_run0.bind (run row27686Orientation.signs 32 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273))).map Grid.toRows)
private def box27686_20_gram1405_run32 : Option (Grid 12) := box27686_20_gram1405_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1405_run32_eq : (box27686_20_gram1405_run0.bind (run row27686Orientation.signs 32 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273)) = box27686_20_gram1405_run32 := by decide +kernel

private def box27686_20_gram1405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1405_run32.bind (run row27686Orientation.signs 12 0x80636082637280726072768160818261862186b963b996b8))).map Grid.toRows)
private def box27686_20_gram1405_run64 : Option (Grid 12) := box27686_20_gram1405_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1405_run64_eq : (box27686_20_gram1405_run32.bind (run row27686Orientation.signs 12 0x80636082637280726072768160818261862186b963b996b8)) = box27686_20_gram1405_run64 := by decide +kernel

private theorem box27686_20_gram1405_run : box27686_20_gram1403_right.bind (run row27686Orientation.signs 76 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273827381732173705197315031a6213270914061a58493a6537653914390436352537170514031984084a743a787a380a3a2735273a073507387a175a1a471a371) = box27686_20_gram1405_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273827381732173705197315031a6213270914061a58493a6537653914390436352537170514031984084a743a787a380a3a2735273a073507387a175a1a471a371 box27686_20_gram1405_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273 box27686_20_gram1405_run32_eq (box27686_20_gram1405_run64_eq))

def box27686_20_gram1405 : Tree 12 := .close 76 0x80636082637280726072768160818261862186b963b996b8b39898b696718261862186b996b898b66175967182618621762186b96175817396717621984084a76175762161a582a32173807387a182a1a621327061a5a273827381732173705197315031a6213270914061a58493a6537653914390436352537170514031984084a743a787a380a3a2735273a073507387a175a1a471a371
private theorem box27686_20_gram1405_checked : box27686_20_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1403_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1405_run (by decide +kernel)

def box27686_20_gram1403 : Tree 12 := .split 8 0x5031217363725371327075a143717031 1 10 (127298699148774) box27686_20_gram1404 box27686_20_gram1405
private theorem box27686_20_gram1403_checked : box27686_20_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1397_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1403_run box27686_20_gram1403_left_eq box27686_20_gram1403_right_eq box27686_20_gram1404_checked box27686_20_gram1405_checked

def box27686_20_gram1397 : Tree 12 := .split 0 0x0 1 7 (-58767201607449) box27686_20_gram1398 box27686_20_gram1403
private theorem box27686_20_gram1397_checked : box27686_20_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1385_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1397_run box27686_20_gram1397_left_eq box27686_20_gram1397_right_eq box27686_20_gram1398_checked box27686_20_gram1403_checked

def box27686_20_gram1385 : Tree 12 := .split 5 0x954143a754a1a471a371 3 7 (53227133008841) box27686_20_gram1386 box27686_20_gram1397
theorem box27686_20_gram1385_checked : box27686_20_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1384_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1385_run box27686_20_gram1385_left_eq box27686_20_gram1385_right_eq box27686_20_gram1386_checked box27686_20_gram1397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
