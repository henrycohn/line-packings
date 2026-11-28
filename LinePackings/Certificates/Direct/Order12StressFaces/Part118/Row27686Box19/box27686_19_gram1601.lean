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
private def box27686_19_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1573_right.bind (run row27686Orientation.signs 5 0x43a761a575a1a471a371))).map Grid.toRows)
private def box27686_19_gram1601_run0 : Option (Grid 12) := box27686_19_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1601_run0_eq : (box27686_19_gram1573_right.bind (run row27686Orientation.signs 5 0x43a761a575a1a471a371)) = box27686_19_gram1601_run0 := by decide +kernel

private theorem box27686_19_gram1601_run : box27686_19_gram1573_right.bind (run row27686Orientation.signs 5 0x43a761a575a1a471a371) = box27686_19_gram1601_run0 :=
  box27686_19_gram1601_run0_eq

private def box27686_19_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1601_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram1601_left : Option (Grid 12) := box27686_19_gram1601_leftRows.map Grid.ofRows
private theorem box27686_19_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1601_run0 0 0 3 7 (100432137046965) false = box27686_19_gram1601_left := by decide +kernel

private def box27686_19_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1601_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram1601_right : Option (Grid 12) := box27686_19_gram1601_rightRows.map Grid.ofRows
private theorem box27686_19_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1601_run0 0 0 3 7 (100432137046965) true = box27686_19_gram1601_right := by decide +kernel

private def box27686_19_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1601_left.bind (run row27686Orientation.signs 3 0xa27332707031))).map Grid.toRows)
private def box27686_19_gram1602_run0 : Option (Grid 12) := box27686_19_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1602_run0_eq : (box27686_19_gram1601_left.bind (run row27686Orientation.signs 3 0xa27332707031)) = box27686_19_gram1602_run0 := by decide +kernel

private theorem box27686_19_gram1602_run : box27686_19_gram1601_left.bind (run row27686Orientation.signs 3 0xa27332707031) = box27686_19_gram1602_run0 :=
  box27686_19_gram1602_run0_eq

private def box27686_19_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1602_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1602_left : Option (Grid 12) := box27686_19_gram1602_leftRows.map Grid.ofRows
private theorem box27686_19_gram1602_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1602_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1602_left := by decide +kernel

private def box27686_19_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1602_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1602_right : Option (Grid 12) := box27686_19_gram1602_rightRows.map Grid.ofRows
private theorem box27686_19_gram1602_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1602_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1602_right := by decide +kernel

private def box27686_19_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1602_left.bind (run row27686Orientation.signs 12 0x213032705371705132a78073507375a1a371437197317031))).map Grid.toRows)
private def box27686_19_gram1603_run0 : Option (Grid 12) := box27686_19_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1603_run0_eq : (box27686_19_gram1602_left.bind (run row27686Orientation.signs 12 0x213032705371705132a78073507375a1a371437197317031)) = box27686_19_gram1603_run0 := by decide +kernel

private theorem box27686_19_gram1603_run : box27686_19_gram1602_left.bind (run row27686Orientation.signs 12 0x213032705371705132a78073507375a1a371437197317031) = box27686_19_gram1603_run0 :=
  box27686_19_gram1603_run0_eq

private def box27686_19_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1603_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1603_left : Option (Grid 12) := box27686_19_gram1603_leftRows.map Grid.ofRows
private theorem box27686_19_gram1603_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1603_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1603_left := by decide +kernel

private def box27686_19_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1603_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1603_right : Option (Grid 12) := box27686_19_gram1603_rightRows.map Grid.ofRows
private theorem box27686_19_gram1603_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1603_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1603_right := by decide +kernel

private def box27686_19_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1603_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a2714031762198a084a0a940213043a782a732a761a587a39143a3514351a0515031a6213270974061a55471537170514031a62184a743a787a375a1a471a371a271))).map Grid.toRows)
private def box27686_19_gram1604_run0 : Option (Grid 12) := box27686_19_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1604_run0_eq : (box27686_19_gram1603_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a2714031762198a084a0a940213043a782a732a761a587a39143a3514351a0515031a6213270974061a55471537170514031a62184a743a787a375a1a471a371a271)) = box27686_19_gram1604_run0 := by decide +kernel

private def box27686_19_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1604_run0.bind (run row27686Orientation.signs 27 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a271))).map Grid.toRows)
private def box27686_19_gram1604_run32 : Option (Grid 12) := box27686_19_gram1604_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1604_run32_eq : (box27686_19_gram1604_run0.bind (run row27686Orientation.signs 27 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a271)) = box27686_19_gram1604_run32 := by decide +kernel

private theorem box27686_19_gram1604_run : box27686_19_gram1603_left.bind (run row27686Orientation.signs 59 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a2714031762198a084a0a940213043a782a732a761a587a39143a3514351a0515031a6213270974061a55471537170514031a62184a743a787a375a1a471a371a271) = box27686_19_gram1604_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a2714031762198a084a0a940213043a782a732a761a587a39143a3514351a0515031a6213270974061a55471537170514031a62184a743a787a375a1a471a371a271 box27686_19_gram1604_run0_eq (box27686_19_gram1604_run32_eq)

def box27686_19_gram1604 : Tree 12 := .close 59 0x81628132826186b996b898b661a59675a6718621762182a032a098409740954086b9957661a596758493819395439143a6719571a2714031762198a084a0a940213043a782a732a761a587a39143a3514351a0515031a6213270974061a55471537170514031a62184a743a787a375a1a471a371a271
private theorem box27686_19_gram1604_checked : box27686_19_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1603_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1604_run (by decide +kernel)

private def box27686_19_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1603_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a271a35132102174537142714231213042a732a775a1a471a351))).map Grid.toRows)
private def box27686_19_gram1605_run0 : Option (Grid 12) := box27686_19_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1605_run0_eq : (box27686_19_gram1603_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a271a35132102174537142714231213042a732a775a1a471a351)) = box27686_19_gram1605_run0 := by decide +kernel

private theorem box27686_19_gram1605_run : box27686_19_gram1603_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a271a35132102174537142714231213042a732a775a1a471a351) = box27686_19_gram1605_run0 :=
  box27686_19_gram1605_run0_eq

def box27686_19_gram1605 : Tree 12 := .close 18 0x321032a721a7a273a372a271a35132102174537142714231213042a732a775a1a471a351
private theorem box27686_19_gram1605_checked : box27686_19_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1603_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1605_run (by decide +kernel)

def box27686_19_gram1603 : Tree 12 := .split 12 0x213032705371705132a78073507375a1a371437197317031 1 10 (150100704149380) box27686_19_gram1604 box27686_19_gram1605
private theorem box27686_19_gram1603_checked : box27686_19_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1602_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1603_run box27686_19_gram1603_left_eq box27686_19_gram1603_right_eq box27686_19_gram1604_checked box27686_19_gram1605_checked

private def box27686_19_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1602_right.bind (run row27686Orientation.signs 32 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271a0515031a621213021a7a27397539543a37254715371a2719541423140313270213042a732a750739143a07287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_19_gram1606_run0 : Option (Grid 12) := box27686_19_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1606_run0_eq : (box27686_19_gram1602_right.bind (run row27686Orientation.signs 32 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271a0515031a621213021a7a27397539543a37254715371a2719541423140313270213042a732a750739143a07287a175a1a4715471a37143717031)) = box27686_19_gram1606_run0 := by decide +kernel

private def box27686_19_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1606_run0.bind (run row27686Orientation.signs 32 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273))).map Grid.toRows)
private def box27686_19_gram1606_run32 : Option (Grid 12) := box27686_19_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1606_run32_eq : (box27686_19_gram1606_run0.bind (run row27686Orientation.signs 32 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273)) = box27686_19_gram1606_run32 := by decide +kernel

private def box27686_19_gram1606_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1606_run32.bind (run row27686Orientation.signs 14 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273))).map Grid.toRows)
private def box27686_19_gram1606_run64 : Option (Grid 12) := box27686_19_gram1606_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1606_run64_eq : (box27686_19_gram1606_run32.bind (run row27686Orientation.signs 14 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273)) = box27686_19_gram1606_run64 := by decide +kernel

private theorem box27686_19_gram1606_run : box27686_19_gram1602_right.bind (run row27686Orientation.signs 78 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271a0515031a621213021a7a27397539543a37254715371a2719541423140313270213042a732a750739143a07287a175a1a4715471a37143717031) = box27686_19_gram1606_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271a0515031a621213021a7a27397539543a37254715371a2719541423140313270213042a732a750739143a07287a175a1a4715471a37143717031 box27686_19_gram1606_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273 box27686_19_gram1606_run32_eq (box27686_19_gram1606_run64_eq))

def box27686_19_gram1606 : Tree 12 := .close 78 0xa8328261a3212130321086b996b832a721a798b661a582a3a2738273a372a671967186717621a32198402130321084a721a7617587a380a3a273a472a372a271427176212130321021a761a5a273a372a6212130321021a761a5a273a372a2713271a0515031a621213021a7a27397539543a37254715371a2719541423140313270213042a732a750739143a07287a175a1a4715471a37143717031
private theorem box27686_19_gram1606_checked : box27686_19_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1602_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1606_run (by decide +kernel)

def box27686_19_gram1602 : Tree 12 := .split 3 0xa27332707031 1 7 (-58290243255845) box27686_19_gram1603 box27686_19_gram1606
private theorem box27686_19_gram1602_checked : box27686_19_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1601_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1602_run box27686_19_gram1602_left_eq box27686_19_gram1602_right_eq box27686_19_gram1603_checked box27686_19_gram1606_checked

private def box27686_19_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1601_right.bind (run row27686Orientation.signs 10 0x213032102130321032a7a351213032a7a2735371))).map Grid.toRows)
private def box27686_19_gram1607_run0 : Option (Grid 12) := box27686_19_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1607_run0_eq : (box27686_19_gram1601_right.bind (run row27686Orientation.signs 10 0x213032102130321032a7a351213032a7a2735371)) = box27686_19_gram1607_run0 := by decide +kernel

private theorem box27686_19_gram1607_run : box27686_19_gram1601_right.bind (run row27686Orientation.signs 10 0x213032102130321032a7a351213032a7a2735371) = box27686_19_gram1607_run0 :=
  box27686_19_gram1607_run0_eq

private def box27686_19_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1607_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1607_left : Option (Grid 12) := box27686_19_gram1607_leftRows.map Grid.ofRows
private theorem box27686_19_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1607_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1607_left := by decide +kernel

private def box27686_19_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1607_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1607_right : Option (Grid 12) := box27686_19_gram1607_rightRows.map Grid.ofRows
private theorem box27686_19_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1607_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1607_right := by decide +kernel

private def box27686_19_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1607_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_19_gram1608_run0 : Option (Grid 12) := box27686_19_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1608_run0_eq : (box27686_19_gram1607_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_19_gram1608_run0 := by decide +kernel

private theorem box27686_19_gram1608_run : box27686_19_gram1607_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_19_gram1608_run0 :=
  box27686_19_gram1608_run0_eq

def box27686_19_gram1608 : Tree 12 := .close 2 0x71a57531
private theorem box27686_19_gram1608_checked : box27686_19_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1607_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1608_run (by decide +kernel)

private def box27686_19_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1607_right.bind (run row27686Orientation.signs 15 0x724142312130321021a7a2712130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_19_gram1609_run0 : Option (Grid 12) := box27686_19_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1609_run0_eq : (box27686_19_gram1607_right.bind (run row27686Orientation.signs 15 0x724142312130321021a7a2712130321042a732a721a7a471a3714371a271)) = box27686_19_gram1609_run0 := by decide +kernel

private theorem box27686_19_gram1609_run : box27686_19_gram1607_right.bind (run row27686Orientation.signs 15 0x724142312130321021a7a2712130321042a732a721a7a471a3714371a271) = box27686_19_gram1609_run0 :=
  box27686_19_gram1609_run0_eq

def box27686_19_gram1609 : Tree 12 := .close 15 0x724142312130321021a7a2712130321042a732a721a7a471a3714371a271
private theorem box27686_19_gram1609_checked : box27686_19_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1607_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1609_run (by decide +kernel)

def box27686_19_gram1607 : Tree 12 := .split 10 0x213032102130321032a7a351213032a7a2735371 1 7 (-58290243255845) box27686_19_gram1608 box27686_19_gram1609
private theorem box27686_19_gram1607_checked : box27686_19_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1601_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1607_run box27686_19_gram1607_left_eq box27686_19_gram1607_right_eq box27686_19_gram1608_checked box27686_19_gram1609_checked

def box27686_19_gram1601 : Tree 12 := .split 5 0x43a761a575a1a471a371 3 7 (100432137046965) box27686_19_gram1602 box27686_19_gram1607
theorem box27686_19_gram1601_checked : box27686_19_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1573_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1601_run box27686_19_gram1601_left_eq box27686_19_gram1601_right_eq box27686_19_gram1602_checked box27686_19_gram1607_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
