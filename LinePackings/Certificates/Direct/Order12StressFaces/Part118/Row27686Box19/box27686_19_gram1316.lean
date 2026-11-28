module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1302_right.bind (run row27686Orientation.signs 12 0x4031762143a76175a97475a354a1a471a371762121303210))).map Grid.toRows)
private def box27686_19_gram1316_run0 : Option (Grid 12) := box27686_19_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1316_run0_eq : (box27686_19_gram1302_right.bind (run row27686Orientation.signs 12 0x4031762143a76175a97475a354a1a471a371762121303210)) = box27686_19_gram1316_run0 := by decide +kernel

private theorem box27686_19_gram1316_run : box27686_19_gram1302_right.bind (run row27686Orientation.signs 12 0x4031762143a76175a97475a354a1a471a371762121303210) = box27686_19_gram1316_run0 :=
  box27686_19_gram1316_run0_eq

private def box27686_19_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1316_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1316_left : Option (Grid 12) := box27686_19_gram1316_leftRows.map Grid.ofRows
private theorem box27686_19_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1316_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1316_left := by decide +kernel

private def box27686_19_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1316_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1316_right : Option (Grid 12) := box27686_19_gram1316_rightRows.map Grid.ofRows
private theorem box27686_19_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1316_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1316_right := by decide +kernel

private def box27686_19_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1316_left.bind (run row27686Orientation.signs 32 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173a0736072763264327132a4716471a37153714231a031703150314031762163216021a9402130321043a7617587a375a3a1732173a07371327032a37153717031))).map Grid.toRows)
private def box27686_19_gram1317_run0 : Option (Grid 12) := box27686_19_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1317_run0_eq : (box27686_19_gram1316_left.bind (run row27686Orientation.signs 32 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173a0736072763264327132a4716471a37153714231a031703150314031762163216021a9402130321043a7617587a375a3a1732173a07371327032a37153717031)) = box27686_19_gram1317_run0 := by decide +kernel

private def box27686_19_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1317_run0.bind (run row27686Orientation.signs 32 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173))).map Grid.toRows)
private def box27686_19_gram1317_run32 : Option (Grid 12) := box27686_19_gram1317_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1317_run32_eq : (box27686_19_gram1317_run0.bind (run row27686Orientation.signs 32 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173)) = box27686_19_gram1317_run32 := by decide +kernel

private def box27686_19_gram1317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1317_run32.bind (run row27686Orientation.signs 23 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a0736072))).map Grid.toRows)
private def box27686_19_gram1317_run64 : Option (Grid 12) := box27686_19_gram1317_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1317_run64_eq : (box27686_19_gram1317_run32.bind (run row27686Orientation.signs 23 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a0736072)) = box27686_19_gram1317_run64 := by decide +kernel

private theorem box27686_19_gram1317_run : box27686_19_gram1316_left.bind (run row27686Orientation.signs 87 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173a0736072763264327132a4716471a37153714231a031703150314031762163216021a9402130321043a7617587a375a3a1732173a07371327032a37153717031) = box27686_19_gram1317_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173a0736072763264327132a4716471a37153714231a031703150314031762163216021a9402130321043a7617587a375a3a1732173a07371327032a37153717031 box27686_19_gram1317_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173 box27686_19_gram1317_run32_eq (box27686_19_gram1317_run64_eq))

def box27686_19_gram1317 : Tree 12 := .close 87 0x5263321063b9b39898b6527321739853537186219640213032106475617595a375a390a3857382732173a073607276328132713287a154a182a1a3715371a0517031403176216321602150216490a940964095402130321043a764756375617587a375a390a382735273a1732173a0736072763264327132a4716471a37153714231a031703150314031762163216021a9402130321043a7617587a375a3a1732173a07371327032a37153717031
private theorem box27686_19_gram1317_checked : box27686_19_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1316_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1317_run (by decide +kernel)

private def box27686_19_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1316_right.bind (run row27686Orientation.signs 14 0x21303210703264a164514031a6212130321043a7617587a375a32173))).map Grid.toRows)
private def box27686_19_gram1318_run0 : Option (Grid 12) := box27686_19_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1318_run0_eq : (box27686_19_gram1316_right.bind (run row27686Orientation.signs 14 0x21303210703264a164514031a6212130321043a7617587a375a32173)) = box27686_19_gram1318_run0 := by decide +kernel

private theorem box27686_19_gram1318_run : box27686_19_gram1316_right.bind (run row27686Orientation.signs 14 0x21303210703264a164514031a6212130321043a7617587a375a32173) = box27686_19_gram1318_run0 :=
  box27686_19_gram1318_run0_eq

private def box27686_19_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1318_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1318_left : Option (Grid 12) := box27686_19_gram1318_leftRows.map Grid.ofRows
private theorem box27686_19_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1318_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1318_left := by decide +kernel

private def box27686_19_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1318_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1318_right : Option (Grid 12) := box27686_19_gram1318_rightRows.map Grid.ofRows
private theorem box27686_19_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1318_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1318_right := by decide +kernel

private def box27686_19_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1318_left.bind (run row27686Orientation.signs 28 0xb1626052547150315273507395436175b794957475a3827396716471537197314031914087a375a3b193a2739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1319_run0 : Option (Grid 12) := box27686_19_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1319_run0_eq : (box27686_19_gram1318_left.bind (run row27686Orientation.signs 28 0xb1626052547150315273507395436175b794957475a3827396716471537197314031914087a375a3b193a2739143a072a371537143717031)) = box27686_19_gram1319_run0 := by decide +kernel

private theorem box27686_19_gram1319_run : box27686_19_gram1318_left.bind (run row27686Orientation.signs 28 0xb1626052547150315273507395436175b794957475a3827396716471537197314031914087a375a3b193a2739143a072a371537143717031) = box27686_19_gram1319_run0 :=
  box27686_19_gram1319_run0_eq

private def box27686_19_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1319_run0 0 0 1 10 (149622328250007) false).map Grid.toRows)
private def box27686_19_gram1319_left : Option (Grid 12) := box27686_19_gram1319_leftRows.map Grid.ofRows
private theorem box27686_19_gram1319_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1319_run0 0 0 1 10 (149622328250007) false = box27686_19_gram1319_left := by decide +kernel

private def box27686_19_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1319_run0 0 0 1 10 (149622328250007) true).map Grid.toRows)
private def box27686_19_gram1319_right : Option (Grid 12) := box27686_19_gram1319_rightRows.map Grid.ofRows
private theorem box27686_19_gram1319_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1319_run0 0 0 1 10 (149622328250007) true = box27686_19_gram1319_right := by decide +kernel

private def box27686_19_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1319_left.bind (run row27686Orientation.signs 24 0xb162b39898b6b29696406490964092a390a3a94090a3a940647590a3985386217621a94061a5857387a182a1a031a621))).map Grid.toRows)
private def box27686_19_gram1320_run0 : Option (Grid 12) := box27686_19_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1320_run0_eq : (box27686_19_gram1319_left.bind (run row27686Orientation.signs 24 0xb162b39898b6b29696406490964092a390a3a94090a3a940647590a3985386217621a94061a5857387a182a1a031a621)) = box27686_19_gram1320_run0 := by decide +kernel

private theorem box27686_19_gram1320_run : box27686_19_gram1319_left.bind (run row27686Orientation.signs 24 0xb162b39898b6b29696406490964092a390a3a94090a3a940647590a3985386217621a94061a5857387a182a1a031a621) = box27686_19_gram1320_run0 :=
  box27686_19_gram1320_run0_eq

private def box27686_19_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1320_run0 0 0 3 7 (35012628337542) false).map Grid.toRows)
private def box27686_19_gram1320_left : Option (Grid 12) := box27686_19_gram1320_leftRows.map Grid.ofRows
private theorem box27686_19_gram1320_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1320_run0 0 0 3 7 (35012628337542) false = box27686_19_gram1320_left := by decide +kernel

private def box27686_19_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1320_run0 0 0 3 7 (35012628337542) true).map Grid.toRows)
private def box27686_19_gram1320_right : Option (Grid 12) := box27686_19_gram1320_rightRows.map Grid.ofRows
private theorem box27686_19_gram1320_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1320_run0 0 0 3 7 (35012628337542) true = box27686_19_gram1320_right := by decide +kernel

private def box27686_19_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1320_left.bind (run row27686Orientation.signs 32 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b78186217621a940964091402130321086b9b39843a76475617587a375a392a390a3b1938573a273827381732173a073985395439143a07260727032a371537143717031))).map Grid.toRows)
private def box27686_19_gram1321_run0 : Option (Grid 12) := box27686_19_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1321_run0_eq : (box27686_19_gram1320_left.bind (run row27686Orientation.signs 32 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b78186217621a940964091402130321086b9b39843a76475617587a375a392a390a3b1938573a273827381732173a073985395439143a07260727032a371537143717031)) = box27686_19_gram1321_run0 := by decide +kernel

private def box27686_19_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1321_run0.bind (run row27686Orientation.signs 30 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b7818621))).map Grid.toRows)
private def box27686_19_gram1321_run32 : Option (Grid 12) := box27686_19_gram1321_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1321_run32_eq : (box27686_19_gram1321_run0.bind (run row27686Orientation.signs 30 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b7818621)) = box27686_19_gram1321_run32 := by decide +kernel

private theorem box27686_19_gram1321_run : box27686_19_gram1320_left.bind (run row27686Orientation.signs 62 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b78186217621a940964091402130321086b9b39843a76475617587a375a392a390a3b1938573a273827381732173a073985395439143a07260727032a371537143717031) = box27686_19_gram1321_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b78186217621a940964091402130321086b9b39843a76475617587a375a392a390a3b1938573a273827381732173a073985395439143a07260727032a371537143717031 box27686_19_gram1321_run0_eq (box27686_19_gram1321_run32_eq)

def box27686_19_gram1321 : Tree 12 := .close 62 0xba73ba63b763a6537653ba92a6327632b781b281b3715371321063b9b39898b6b296b17663756175b193b783a273827381739853954382a1b78186217621a940964091402130321086b9b39843a76475617587a375a392a390a3b1938573a273827381732173a073985395439143a07260727032a371537143717031
private theorem box27686_19_gram1321_checked : box27686_19_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1320_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1321_run (by decide +kernel)

private def box27686_19_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1320_right.bind (run row27686Orientation.signs 32 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a5817398539543b162b781a621862176219640914021303210b29664756375617587a375a392a390a3b193b7838573a2738273817321739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1322_run0 : Option (Grid 12) := box27686_19_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1322_run0_eq : (box27686_19_gram1320_right.bind (run row27686Orientation.signs 32 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a5817398539543b162b781a621862176219640914021303210b29664756375617587a375a392a390a3b193b7838573a2738273817321739143a072a371537143717031)) = box27686_19_gram1322_run0 := by decide +kernel

private def box27686_19_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1322_run0.bind (run row27686Orientation.signs 15 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a58173))).map Grid.toRows)
private def box27686_19_gram1322_run32 : Option (Grid 12) := box27686_19_gram1322_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1322_run32_eq : (box27686_19_gram1322_run0.bind (run row27686Orientation.signs 15 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a58173)) = box27686_19_gram1322_run32 := by decide +kernel

private theorem box27686_19_gram1322_run : box27686_19_gram1320_right.bind (run row27686Orientation.signs 47 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a5817398539543b162b781a621862176219640914021303210b29664756375617587a375a392a390a3b193b7838573a2738273817321739143a072a371537143717031) = box27686_19_gram1322_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a5817398539543b162b781a621862176219640914021303210b29664756375617587a375a392a390a3b193b7838573a2738273817321739143a072a371537143717031 box27686_19_gram1322_run0_eq (box27686_19_gram1322_run32_eq)

def box27686_19_gram1322 : Tree 12 := .close 47 0xb1766175b193b783763287a1b781b371321063b9b39898b6b17661a5817398539543b162b781a621862176219640914021303210b29664756375617587a375a392a390a3b193b7838573a2738273817321739143a072a371537143717031
private theorem box27686_19_gram1322_checked : box27686_19_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1320_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1322_run (by decide +kernel)

def box27686_19_gram1320 : Tree 12 := .split 24 0xb162b39898b6b29696406490964092a390a3a94090a3a940647590a3985386217621a94061a5857387a182a1a031a621 3 7 (35012628337542) box27686_19_gram1321 box27686_19_gram1322
private theorem box27686_19_gram1320_checked : box27686_19_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1319_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1320_run box27686_19_gram1320_left_eq box27686_19_gram1320_right_eq box27686_19_gram1321_checked box27686_19_gram1322_checked

private def box27686_19_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1319_right.bind (run row27686Orientation.signs 24 0x81b6b17661a5b193b783b162a632763287a1b7818621762132a063b981a7b3756375617575a3b78387a182a1a371a031))).map Grid.toRows)
private def box27686_19_gram1323_run0 : Option (Grid 12) := box27686_19_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1323_run0_eq : (box27686_19_gram1319_right.bind (run row27686Orientation.signs 24 0x81b6b17661a5b193b783b162a632763287a1b7818621762132a063b981a7b3756375617575a3b78387a182a1a371a031)) = box27686_19_gram1323_run0 := by decide +kernel

private theorem box27686_19_gram1323_run : box27686_19_gram1319_right.bind (run row27686Orientation.signs 24 0x81b6b17661a5b193b783b162a632763287a1b7818621762132a063b981a7b3756375617575a3b78387a182a1a371a031) = box27686_19_gram1323_run0 :=
  box27686_19_gram1323_run0_eq

def box27686_19_gram1323 : Tree 12 := .close 24 0x81b6b17661a5b193b783b162a632763287a1b7818621762132a063b981a7b3756375617575a3b78387a182a1a371a031
private theorem box27686_19_gram1323_checked : box27686_19_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1319_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1323_run (by decide +kernel)

def box27686_19_gram1319 : Tree 12 := .split 28 0xb1626052547150315273507395436175b794957475a3827396716471537197314031914087a375a3b193a2739143a072a371537143717031 1 10 (149622328250007) box27686_19_gram1320 box27686_19_gram1323
private theorem box27686_19_gram1319_checked : box27686_19_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1318_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1319_run box27686_19_gram1319_left_eq box27686_19_gram1319_right_eq box27686_19_gram1320_checked box27686_19_gram1323_checked

private def box27686_19_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1318_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a07397539543a07287a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_19_gram1324_run0 : Option (Grid 12) := box27686_19_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1324_run0_eq : (box27686_19_gram1318_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a07397539543a07287a1a4715471a3715371437170317621)) = box27686_19_gram1324_run0 := by decide +kernel

private def box27686_19_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1324_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596a375a3))).map Grid.toRows)
private def box27686_19_gram1324_run32 : Option (Grid 12) := box27686_19_gram1324_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1324_run32_eq : (box27686_19_gram1324_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596a375a3)) = box27686_19_gram1324_run32 := by decide +kernel

private theorem box27686_19_gram1324_run : box27686_19_gram1318_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a07397539543a07287a1a4715471a3715371437170317621) = box27686_19_gram1324_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a07397539543a07287a1a4715471a3715371437170317621 box27686_19_gram1324_run0_eq (box27686_19_gram1324_run32_eq)

def box27686_19_gram1324 : Tree 12 := .close 39 0x63b996b8b39898b6637596a375a39853954354a1867163715371a62176216321a9402130321043a761759574a17487a375a385732173a07397539543a07287a1a4715471a3715371437170317621
private theorem box27686_19_gram1324_checked : box27686_19_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1324_run (by decide +kernel)

def box27686_19_gram1318 : Tree 12 := .split 14 0x21303210703264a164514031a6212130321043a7617587a375a32173 1 7 (-35337628032461) box27686_19_gram1319 box27686_19_gram1324
private theorem box27686_19_gram1318_checked : box27686_19_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1316_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1318_run box27686_19_gram1318_left_eq box27686_19_gram1318_right_eq box27686_19_gram1319_checked box27686_19_gram1324_checked

def box27686_19_gram1316 : Tree 12 := .split 12 0x4031762143a76175a97475a354a1a471a371762121303210 3 7 (29065400273049) box27686_19_gram1317 box27686_19_gram1318
theorem box27686_19_gram1316_checked : box27686_19_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1302_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1316_run box27686_19_gram1316_left_eq box27686_19_gram1316_right_eq box27686_19_gram1317_checked box27686_19_gram1318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
