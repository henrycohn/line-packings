module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30204_5_start : Option (Grid 12) := box30204_5_startRows.map Grid.ofRows
private theorem box30204_5_start_eq : (some (angleStart row30204Pattern row30204Cuts (206004498580110, 206373934487043))) = box30204_5_start := by decide +kernel

private def box30204_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_start.bind (run row30204Orientation.signs 12 0xb69481b9b4a8b498a8949864a397439798a682a642a66194))).map Grid.toRows)
private def box30204_5_gram0_run0 : Option (Grid 12) := box30204_5_gram0_run0Rows.map Grid.ofRows
private theorem box30204_5_gram0_run0_eq : (box30204_5_start.bind (run row30204Orientation.signs 12 0xb69481b9b4a8b498a8949864a397439798a682a642a66194)) = box30204_5_gram0_run0 := by decide +kernel

private theorem box30204_5_gram0_run : box30204_5_start.bind (run row30204Orientation.signs 12 0xb69481b9b4a8b498a8949864a397439798a682a642a66194) = box30204_5_gram0_run0 :=
  box30204_5_gram0_run0_eq

private def box30204_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram0_run0 0 0 3 4 (81495545430729) false).map Grid.toRows)
private def box30204_5_gram0_left : Option (Grid 12) := box30204_5_gram0_leftRows.map Grid.ofRows
private theorem box30204_5_gram0_left_eq : splitChild? row30204Orientation.signs box30204_5_gram0_run0 0 0 3 4 (81495545430729) false = box30204_5_gram0_left := by decide +kernel

private def box30204_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram0_run0 0 0 3 4 (81495545430729) true).map Grid.toRows)
private def box30204_5_gram0_right : Option (Grid 12) := box30204_5_gram0_rightRows.map Grid.ofRows
private theorem box30204_5_gram0_right_eq : splitChild? row30204Orientation.signs box30204_5_gram0_run0 0 0 3 4 (81495545430729) true = box30204_5_gram0_right := by decide +kernel

private def box30204_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram0_left.bind (run row30204Orientation.signs 6 0x21976072769393a6a364a394))).map Grid.toRows)
private def box30204_5_gram1_run0 : Option (Grid 12) := box30204_5_gram1_run0Rows.map Grid.ofRows
private theorem box30204_5_gram1_run0_eq : (box30204_5_gram0_left.bind (run row30204Orientation.signs 6 0x21976072769393a6a364a394)) = box30204_5_gram1_run0 := by decide +kernel

private theorem box30204_5_gram1_run : box30204_5_gram0_left.bind (run row30204Orientation.signs 6 0x21976072769393a6a364a394) = box30204_5_gram1_run0 :=
  box30204_5_gram1_run0_eq

private def box30204_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram1_run0 0 0 3 4 (50779826758353) false).map Grid.toRows)
private def box30204_5_gram1_left : Option (Grid 12) := box30204_5_gram1_leftRows.map Grid.ofRows
private theorem box30204_5_gram1_left_eq : splitChild? row30204Orientation.signs box30204_5_gram1_run0 0 0 3 4 (50779826758353) false = box30204_5_gram1_left := by decide +kernel

private def box30204_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram1_run0 0 0 3 4 (50779826758353) true).map Grid.toRows)
private def box30204_5_gram1_right : Option (Grid 12) := box30204_5_gram1_rightRows.map Grid.ofRows
private theorem box30204_5_gram1_right_eq : splitChild? row30204Orientation.signs box30204_5_gram1_run0 0 0 3 4 (50779826758353) true = box30204_5_gram1_right := by decide +kernel

private def box30204_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram1_left.bind (run row30204Orientation.signs 32 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b14031613031204210326440636143214360b1403142306130312021bab0a83264a164b08361438043a0724072403142303120219774a6926476a376937193a0834263a0634031312032a793a6b394a364))).map Grid.toRows)
private def box30204_5_gram2_run0 : Option (Grid 12) := box30204_5_gram2_run0Rows.map Grid.ofRows
private theorem box30204_5_gram2_run0_eq : (box30204_5_gram1_left.bind (run row30204Orientation.signs 32 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b14031613031204210326440636143214360b1403142306130312021bab0a83264a164b08361438043a0724072403142303120219774a6926476a376937193a0834263a0634031312032a793a6b394a364)) = box30204_5_gram2_run0 := by decide +kernel

private def box30204_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram2_run0.bind (run row30204Orientation.signs 32 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b140316130312042103264406361432143))).map Grid.toRows)
private def box30204_5_gram2_run32 : Option (Grid 12) := box30204_5_gram2_run32Rows.map Grid.ofRows
private theorem box30204_5_gram2_run32_eq : (box30204_5_gram2_run0.bind (run row30204Orientation.signs 32 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b140316130312042103264406361432143)) = box30204_5_gram2_run32 := by decide +kernel

private def box30204_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram2_run32.bind (run row30204Orientation.signs 1 0x4362))).map Grid.toRows)
private def box30204_5_gram2_run64 : Option (Grid 12) := box30204_5_gram2_run64Rows.map Grid.ofRows
private theorem box30204_5_gram2_run64_eq : (box30204_5_gram2_run32.bind (run row30204Orientation.signs 1 0x4362)) = box30204_5_gram2_run64 := by decide +kernel

private theorem box30204_5_gram2_run : box30204_5_gram1_left.bind (run row30204Orientation.signs 65 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b14031613031204210326440636143214360b1403142306130312021bab0a83264a164b08361438043a0724072403142303120219774a6926476a376937193a0834263a0634031312032a793a6b394a364) = box30204_5_gram2_run64 :=
  run_from_eq row30204Orientation.signs 32 33 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b14031613031204210326440636143214360b1403142306130312021bab0a83264a164b08361438043a0724072403142303120219774a6926476a376937193a0834263a0634031312032a793a6b394a364 box30204_5_gram2_run0_eq (run_from_eq row30204Orientation.signs 32 1 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b140316130312042103264406361432143 box30204_5_gram2_run32_eq (box30204_5_gram2_run64_eq))

def box30204_5_gram2 : Tree 12 := .close 65 0x436242312130312032a7a29621a4a26492643264a1644263614342316120312032a7a29692643264a19392432143604360b14031613031204210326440636143214360b1403142306130312021bab0a83264a164b08361438043a0724072403142303120219774a6926476a376937193a0834263a0634031312032a793a6b394a364
private theorem box30204_5_gram2_checked : box30204_5_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30204_5_gram2_run (by decide +kernel)

private def box30204_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram1_right.bind (run row30204Orientation.signs 19 0x21977193a07260724072312074a676a3769374934263a063215381b932a793a69864a3648643))).map Grid.toRows)
private def box30204_5_gram3_run0 : Option (Grid 12) := box30204_5_gram3_run0Rows.map Grid.ofRows
private theorem box30204_5_gram3_run0_eq : (box30204_5_gram1_right.bind (run row30204Orientation.signs 19 0x21977193a07260724072312074a676a3769374934263a063215381b932a793a69864a3648643)) = box30204_5_gram3_run0 := by decide +kernel

private theorem box30204_5_gram3_run : box30204_5_gram1_right.bind (run row30204Orientation.signs 19 0x21977193a07260724072312074a676a3769374934263a063215381b932a793a69864a3648643) = box30204_5_gram3_run0 :=
  box30204_5_gram3_run0_eq

private def box30204_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram3_run0 0 0 3 4 (66137686094541) false).map Grid.toRows)
private def box30204_5_gram3_left : Option (Grid 12) := box30204_5_gram3_leftRows.map Grid.ofRows
private theorem box30204_5_gram3_left_eq : splitChild? row30204Orientation.signs box30204_5_gram3_run0 0 0 3 4 (66137686094541) false = box30204_5_gram3_left := by decide +kernel

private def box30204_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram3_run0 0 0 3 4 (66137686094541) true).map Grid.toRows)
private def box30204_5_gram3_right : Option (Grid 12) := box30204_5_gram3_rightRows.map Grid.ofRows
private theorem box30204_5_gram3_right_eq : splitChild? row30204Orientation.signs box30204_5_gram3_run0 0 0 3 4 (66137686094541) true = box30204_5_gram3_right := by decide +kernel

private def box30204_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram3_left.bind (run row30204Orientation.signs 32 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043607240724230312021bab2a874a6ba94b694a16497a376a376937493a193b083a08342636143403182303120b4a8b49832a793a6a894b3949864a36486438043))).map Grid.toRows)
private def box30204_5_gram4_run0 : Option (Grid 12) := box30204_5_gram4_run0Rows.map Grid.ofRows
private theorem box30204_5_gram4_run0_eq : (box30204_5_gram3_left.bind (run row30204Orientation.signs 32 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043607240724230312021bab2a874a6ba94b694a16497a376a376937493a193b083a08342636143403182303120b4a8b49832a793a6a894b3949864a36486438043)) = box30204_5_gram4_run0 := by decide +kernel

private def box30204_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram4_run0.bind (run row30204Orientation.signs 32 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043))).map Grid.toRows)
private def box30204_5_gram4_run32 : Option (Grid 12) := box30204_5_gram4_run32Rows.map Grid.ofRows
private theorem box30204_5_gram4_run32_eq : (box30204_5_gram4_run0.bind (run row30204Orientation.signs 32 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043)) = box30204_5_gram4_run32 := by decide +kernel

private def box30204_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram4_run32.bind (run row30204Orientation.signs 5 0x21757264719374a27642))).map Grid.toRows)
private def box30204_5_gram4_run64 : Option (Grid 12) := box30204_5_gram4_run64Rows.map Grid.ofRows
private theorem box30204_5_gram4_run64_eq : (box30204_5_gram4_run32.bind (run row30204Orientation.signs 5 0x21757264719374a27642)) = box30204_5_gram4_run64 := by decide +kernel

private theorem box30204_5_gram4_run : box30204_5_gram3_left.bind (run row30204Orientation.signs 69 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043607240724230312021bab2a874a6ba94b694a16497a376a376937493a193b083a08342636143403182303120b4a8b49832a793a6a894b3949864a36486438043) = box30204_5_gram4_run64 :=
  run_from_eq row30204Orientation.signs 32 37 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043607240724230312021bab2a874a6ba94b694a16497a376a376937493a193b083a08342636143403182303120b4a8b49832a793a6a894b3949864a36486438043 box30204_5_gram4_run0_eq (run_from_eq row30204Orientation.signs 32 5 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043 box30204_5_gram4_run32_eq (box30204_5_gram4_run64_eq))

def box30204_5_gram4 : Tree 12 := .close 69 0x21757264719374a2764242614231613021303120321021866184318481436143604360b14031312082ba81b9b2a8b0a82186918461844063814361438230312082ba81b9914321438043607240724230312021bab2a874a6ba94b694a16497a376a376937493a193b083a08342636143403182303120b4a8b49832a793a6a894b3949864a36486438043
private theorem box30204_5_gram4_checked : box30204_5_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30204_5_gram4_run (by decide +kernel)

private def box30204_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram3_right.bind (run row30204Orientation.signs 32 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94b3949184a16495b397a376a380a3426381438230312082ba21ba81b9b4a8b3a8ba98b49832a793a65486a894b38461849864a364536486439543804340724230))).map Grid.toRows)
private def box30204_5_gram5_run0 : Option (Grid 12) := box30204_5_gram5_run0Rows.map Grid.ofRows
private theorem box30204_5_gram5_run0_eq : (box30204_5_gram3_right.bind (run row30204Orientation.signs 32 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94b3949184a16495b397a376a380a3426381438230312082ba21ba81b9b4a8b3a8ba98b49832a793a65486a894b38461849864a364536486439543804340724230)) = box30204_5_gram5_run0 := by decide +kernel

private def box30204_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram5_run0.bind (run row30204Orientation.signs 32 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94))).map Grid.toRows)
private def box30204_5_gram5_run32 : Option (Grid 12) := box30204_5_gram5_run32Rows.map Grid.ofRows
private theorem box30204_5_gram5_run32_eq : (box30204_5_gram5_run0.bind (run row30204Orientation.signs 32 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94)) = box30204_5_gram5_run32 := by decide +kernel

private def box30204_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram5_run32.bind (run row30204Orientation.signs 19 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120))).map Grid.toRows)
private def box30204_5_gram5_run64 : Option (Grid 12) := box30204_5_gram5_run64Rows.map Grid.ofRows
private theorem box30204_5_gram5_run64_eq : (box30204_5_gram5_run32.bind (run row30204Orientation.signs 19 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120)) = box30204_5_gram5_run64 := by decide +kernel

private theorem box30204_5_gram5_run : box30204_5_gram3_right.bind (run row30204Orientation.signs 83 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94b3949184a16495b397a376a380a3426381438230312082ba21ba81b9b4a8b3a8ba98b49832a793a65486a894b38461849864a364536486439543804340724230) = box30204_5_gram5_run64 :=
  run_from_eq row30204Orientation.signs 32 51 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94b3949184a16495b397a376a380a3426381438230312082ba21ba81b9b4a8b3a8ba98b49832a793a65486a894b38461849864a364536486439543804340724230 box30204_5_gram5_run0_eq (run_from_eq row30204Orientation.signs 32 19 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94 box30204_5_gram5_run32_eq (box30204_5_gram5_run64_eq))

def box30204_5_gram5 : Tree 12 := .close 83 0x716565b461b454b37193b483615265425342b691b391b4614261b64154314231613021303120321061b9539742862186719531b49184618460743264816495b37493407240318230613021303120321082ba21ba81b9b6a8b3a8b2a8539774a6428631b4ba94b3949184a16495b397a376a380a3426381438230312082ba21ba81b9b4a8b3a8ba98b49832a793a65486a894b38461849864a364536486439543804340724230
private theorem box30204_5_gram5_checked : box30204_5_gram5.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30204_5_gram5_run (by decide +kernel)

def box30204_5_gram3 : Tree 12 := .split 19 0x21977193a07260724072312074a676a3769374934263a063215381b932a793a69864a3648643 3 4 (66137686094541) box30204_5_gram4 box30204_5_gram5
private theorem box30204_5_gram3_checked : box30204_5_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_5_gram3_run box30204_5_gram3_left_eq box30204_5_gram3_right_eq box30204_5_gram4_checked box30204_5_gram5_checked

def box30204_5_gram1 : Tree 12 := .split 6 0x21976072769393a6a364a394 3 4 (50779826758353) box30204_5_gram2 box30204_5_gram3
private theorem box30204_5_gram1_checked : box30204_5_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_5_gram1_run box30204_5_gram1_left_eq box30204_5_gram1_right_eq box30204_5_gram2_checked box30204_5_gram3_checked

private def box30204_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364))).map Grid.toRows)
private def box30204_5_gram6_run0 : Option (Grid 12) := box30204_5_gram6_run0Rows.map Grid.ofRows
private theorem box30204_5_gram6_run0_eq : (box30204_5_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364)) = box30204_5_gram6_run0 := by decide +kernel

private theorem box30204_5_gram6_run : box30204_5_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364) = box30204_5_gram6_run0 :=
  box30204_5_gram6_run0_eq

private def box30204_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram6_run0 0 0 3 4 (112211264103105) false).map Grid.toRows)
private def box30204_5_gram6_left : Option (Grid 12) := box30204_5_gram6_leftRows.map Grid.ofRows
private theorem box30204_5_gram6_left_eq : splitChild? row30204Orientation.signs box30204_5_gram6_run0 0 0 3 4 (112211264103105) false = box30204_5_gram6_left := by decide +kernel

private def box30204_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_5_gram6_run0 0 0 3 4 (112211264103105) true).map Grid.toRows)
private def box30204_5_gram6_right : Option (Grid 12) := box30204_5_gram6_rightRows.map Grid.ofRows
private theorem box30204_5_gram6_right_eq : splitChild? row30204Orientation.signs box30204_5_gram6_run0 0 0 3 4 (112211264103105) true = box30204_5_gram6_right := by decide +kernel

private def box30204_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram6_left.bind (run row30204Orientation.signs 32 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b9539721977195918495b382ba81b99184816461303120539721977195318495b37493549371934263607281b9b3a832a793a6a8949864a36432648643764395436543))).map Grid.toRows)
private def box30204_5_gram7_run0 : Option (Grid 12) := box30204_5_gram7_run0Rows.map Grid.ofRows
private theorem box30204_5_gram7_run0_eq : (box30204_5_gram6_left.bind (run row30204Orientation.signs 32 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b9539721977195918495b382ba81b99184816461303120539721977195318495b37493549371934263607281b9b3a832a793a6a8949864a36432648643764395436543)) = box30204_5_gram7_run0 := by decide +kernel

private def box30204_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram7_run0.bind (run row30204Orientation.signs 32 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b95397))).map Grid.toRows)
private def box30204_5_gram7_run32 : Option (Grid 12) := box30204_5_gram7_run32Rows.map Grid.ofRows
private theorem box30204_5_gram7_run32_eq : (box30204_5_gram7_run0.bind (run row30204Orientation.signs 32 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b95397)) = box30204_5_gram7_run32 := by decide +kernel

private def box30204_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram7_run32.bind (run row30204Orientation.signs 15 0x81428132824132418231423121303120321081b942962186619591a49184))).map Grid.toRows)
private def box30204_5_gram7_run64 : Option (Grid 12) := box30204_5_gram7_run64Rows.map Grid.ofRows
private theorem box30204_5_gram7_run64_eq : (box30204_5_gram7_run32.bind (run row30204Orientation.signs 15 0x81428132824132418231423121303120321081b942962186619591a49184)) = box30204_5_gram7_run64 := by decide +kernel

private theorem box30204_5_gram7_run : box30204_5_gram6_left.bind (run row30204Orientation.signs 79 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b9539721977195918495b382ba81b99184816461303120539721977195318495b37493549371934263607281b9b3a832a793a6a8949864a36432648643764395436543) = box30204_5_gram7_run64 :=
  run_from_eq row30204Orientation.signs 32 47 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b9539721977195918495b382ba81b99184816461303120539721977195318495b37493549371934263607281b9b3a832a793a6a8949864a36432648643764395436543 box30204_5_gram7_run0_eq (run_from_eq row30204Orientation.signs 32 15 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b95397 box30204_5_gram7_run32_eq (box30204_5_gram7_run64_eq))

def box30204_5_gram7 : Tree 12 := .close 79 0x81428132824132418231423121303120321081b942962186619591a4918431848264a164816495b3a19361526542b3919271427154618230613021303120321081b953972197719591846184318495b3719380434072b391312081b9539721977195918495b382ba81b99184816461303120539721977195318495b37493549371934263607281b9b3a832a793a6a8949864a36432648643764395436543
private theorem box30204_5_gram7_checked : box30204_5_gram7.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30204_5_gram7_run (by decide +kernel)

private def box30204_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_5_gram6_right.bind (run row30204Orientation.signs 12 0x3251324142302130312021ba53a73184a564a36432645463))).map Grid.toRows)
private def box30204_5_gram8_run0 : Option (Grid 12) := box30204_5_gram8_run0Rows.map Grid.ofRows
private theorem box30204_5_gram8_run0_eq : (box30204_5_gram6_right.bind (run row30204Orientation.signs 12 0x3251324142302130312021ba53a73184a564a36432645463)) = box30204_5_gram8_run0 := by decide +kernel

private theorem box30204_5_gram8_run : box30204_5_gram6_right.bind (run row30204Orientation.signs 12 0x3251324142302130312021ba53a73184a564a36432645463) = box30204_5_gram8_run0 :=
  box30204_5_gram8_run0_eq

def box30204_5_gram8 : Tree 12 := .close 12 0x3251324142302130312021ba53a73184a564a36432645463
private theorem box30204_5_gram8_checked : box30204_5_gram8.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30204_5_gram8_run (by decide +kernel)

def box30204_5_gram6 : Tree 12 := .split 2 0xb3845364 3 4 (112211264103105) box30204_5_gram7 box30204_5_gram8
private theorem box30204_5_gram6_checked : box30204_5_gram6.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_5_gram6_run box30204_5_gram6_left_eq box30204_5_gram6_right_eq box30204_5_gram7_checked box30204_5_gram8_checked

def box30204_5_gram0 : Tree 12 := .split 12 0xb69481b9b4a8b498a8949864a397439798a682a642a66194 3 4 (81495545430729) box30204_5_gram1 box30204_5_gram6
private theorem box30204_5_gram0_checked : box30204_5_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_5_start = true :=
  Tree.checkToFrom_split_eq box30204_5_gram0_run box30204_5_gram0_left_eq box30204_5_gram0_right_eq box30204_5_gram1_checked box30204_5_gram6_checked

def box30204_5 : CoherenceTree 12 := .box box30204_5_gram0

theorem box30204_5_checked : box30204_5.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30204_5_gram0)
    box30204_5_start_eq box30204_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
