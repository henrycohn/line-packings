module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram7_left.bind (run row5620Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5620_12_gram8_run0 : Option (Grid 12) := box5620_12_gram8_run0Rows.map Grid.ofRows
private theorem box5620_12_gram8_run0_eq : (box5620_12_gram7_left.bind (run row5620Orientation.signs 2 0xa193a397)) = box5620_12_gram8_run0 := by decide +kernel

private theorem box5620_12_gram8_run : box5620_12_gram7_left.bind (run row5620Orientation.signs 2 0xa193a397) = box5620_12_gram8_run0 :=
  box5620_12_gram8_run0_eq

private def box5620_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram8_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5620_12_gram8_left : Option (Grid 12) := box5620_12_gram8_leftRows.map Grid.ofRows
private theorem box5620_12_gram8_left_eq : splitChild? row5620Orientation.signs box5620_12_gram8_run0 0 0 1 9 (47077777583876) false = box5620_12_gram8_left := by decide +kernel

private def box5620_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram8_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5620_12_gram8_right : Option (Grid 12) := box5620_12_gram8_rightRows.map Grid.ofRows
private theorem box5620_12_gram8_right_eq : splitChild? row5620Orientation.signs box5620_12_gram8_run0 0 0 1 9 (47077777583876) true = box5620_12_gram8_right := by decide +kernel

private def box5620_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram8_left.bind (run row5620Orientation.signs 3 0xa295a1949261))).map Grid.toRows)
private def box5620_12_gram9_run0 : Option (Grid 12) := box5620_12_gram9_run0Rows.map Grid.ofRows
private theorem box5620_12_gram9_run0_eq : (box5620_12_gram8_left.bind (run row5620Orientation.signs 3 0xa295a1949261)) = box5620_12_gram9_run0 := by decide +kernel

private theorem box5620_12_gram9_run : box5620_12_gram8_left.bind (run row5620Orientation.signs 3 0xa295a1949261) = box5620_12_gram9_run0 :=
  box5620_12_gram9_run0_eq

private def box5620_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram9_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram9_left : Option (Grid 12) := box5620_12_gram9_leftRows.map Grid.ofRows
private theorem box5620_12_gram9_left_eq : splitChild? row5620Orientation.signs box5620_12_gram9_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram9_left := by decide +kernel

private def box5620_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram9_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram9_right : Option (Grid 12) := box5620_12_gram9_rightRows.map Grid.ofRows
private theorem box5620_12_gram9_right_eq : splitChild? row5620Orientation.signs box5620_12_gram9_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram9_right := by decide +kernel

private def box5620_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram9_left.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a29392613261803121908396a49390639843814343919031))).map Grid.toRows)
private def box5620_12_gram10_run0 : Option (Grid 12) := box5620_12_gram10_run0Rows.map Grid.ofRows
private theorem box5620_12_gram10_run0_eq : (box5620_12_gram9_left.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a29392613261803121908396a49390639843814343919031)) = box5620_12_gram10_run0 := by decide +kernel

private def box5620_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_run0.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a293926132618031))).map Grid.toRows)
private def box5620_12_gram10_run8 : Option (Grid 12) := box5620_12_gram10_run8Rows.map Grid.ofRows
private theorem box5620_12_gram10_run8_eq : (box5620_12_gram10_run0.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a293926132618031)) = box5620_12_gram10_run8 := by decide +kernel

private def box5620_12_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_run8.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2))).map Grid.toRows)
private def box5620_12_gram10_run16 : Option (Grid 12) := box5620_12_gram10_run16Rows.map Grid.ofRows
private theorem box5620_12_gram10_run16_eq : (box5620_12_gram10_run8.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2)) = box5620_12_gram10_run16 := by decide +kernel

private def box5620_12_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_run16.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a26032))).map Grid.toRows)
private def box5620_12_gram10_run24 : Option (Grid 12) := box5620_12_gram10_run24Rows.map Grid.ofRows
private theorem box5620_12_gram10_run24_eq : (box5620_12_gram10_run16.bind (run row5620Orientation.signs 8 0x9063603292612190321072a9a295a293906395a26032)) = box5620_12_gram10_run24 := by decide +kernel

private def box5620_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_run24.bind (run row5620Orientation.signs 3 0x906360329261))).map Grid.toRows)
private def box5620_12_gram10_run32 : Option (Grid 12) := box5620_12_gram10_run32Rows.map Grid.ofRows
private theorem box5620_12_gram10_run32_eq : (box5620_12_gram10_run24.bind (run row5620Orientation.signs 3 0x906360329261)) = box5620_12_gram10_run32 := by decide +kernel

private theorem box5620_12_gram10_run : box5620_12_gram9_left.bind (run row5620Orientation.signs 35 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a29392613261803121908396a49390639843814343919031) = box5620_12_gram10_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a29392613261803121908396a49390639843814343919031 box5620_12_gram10_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a293926132618031 box5620_12_gram10_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a2 box5620_12_gram10_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x9063603292612190321072a9a295a293906395a26032 box5620_12_gram10_run24_eq (box5620_12_gram10_run32_eq))))

private def box5620_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram10_run32 0 0 7 9 (-197215400650879) false).map Grid.toRows)
private def box5620_12_gram10_left : Option (Grid 12) := box5620_12_gram10_leftRows.map Grid.ofRows
private theorem box5620_12_gram10_left_eq : splitChild? row5620Orientation.signs box5620_12_gram10_run32 0 0 7 9 (-197215400650879) false = box5620_12_gram10_left := by decide +kernel

private def box5620_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram10_run32 0 0 7 9 (-197215400650879) true).map Grid.toRows)
private def box5620_12_gram10_right : Option (Grid 12) := box5620_12_gram10_rightRows.map Grid.ofRows
private theorem box5620_12_gram10_right_eq : splitChild? row5620Orientation.signs box5620_12_gram10_run32 0 0 7 9 (-197215400650879) true = box5620_12_gram10_right := by decide +kernel

private def box5620_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_left.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a29572939873906395a260328291326121903210))).map Grid.toRows)
private def box5620_12_gram11_run0 : Option (Grid 12) := box5620_12_gram11_run0Rows.map Grid.ofRows
private theorem box5620_12_gram11_run0_eq : (box5620_12_gram10_left.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a29572939873906395a260328291326121903210)) = box5620_12_gram11_run0 := by decide +kernel

private def box5620_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run0.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a2957293))).map Grid.toRows)
private def box5620_12_gram11_run8 : Option (Grid 12) := box5620_12_gram11_run8Rows.map Grid.ofRows
private theorem box5620_12_gram11_run8_eq : (box5620_12_gram11_run0.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a2957293)) = box5620_12_gram11_run8 := by decide +kernel

private def box5620_12_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run8.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a1326032326121903210))).map Grid.toRows)
private def box5620_12_gram11_run16 : Option (Grid 12) := box5620_12_gram11_run16Rows.map Grid.ofRows
private theorem box5620_12_gram11_run16_eq : (box5620_12_gram11_run8.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a1326032326121903210)) = box5620_12_gram11_run16 := by decide +kernel

private def box5620_12_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run16.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743))).map Grid.toRows)
private def box5620_12_gram11_run24 : Option (Grid 12) := box5620_12_gram11_run24Rows.map Grid.ofRows
private theorem box5620_12_gram11_run24_eq : (box5620_12_gram11_run16.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743)) = box5620_12_gram11_run24 := by decide +kernel

private def box5620_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run24.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286))).map Grid.toRows)
private def box5620_12_gram11_run32 : Option (Grid 12) := box5620_12_gram11_run32Rows.map Grid.ofRows
private theorem box5620_12_gram11_run32_eq : (box5620_12_gram11_run24.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286)) = box5620_12_gram11_run32 := by decide +kernel

private def box5620_12_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run32.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a1326032829195212190))).map Grid.toRows)
private def box5620_12_gram11_run40 : Option (Grid 12) := box5620_12_gram11_run40Rows.map Grid.ofRows
private theorem box5620_12_gram11_run40_eq : (box5620_12_gram11_run32.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a1326032829195212190)) = box5620_12_gram11_run40 := by decide +kernel

private def box5620_12_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run40.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a06390638072))).map Grid.toRows)
private def box5620_12_gram11_run48 : Option (Grid 12) := box5620_12_gram11_run48Rows.map Grid.ofRows
private theorem box5620_12_gram11_run48_eq : (box5620_12_gram11_run40.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297928690a57293a0839873a06390638072)) = box5620_12_gram11_run48 := by decide +kernel

private def box5620_12_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram11_run48.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297))).map Grid.toRows)
private def box5620_12_gram11_run56 : Option (Grid 12) := box5620_12_gram11_run56Rows.map Grid.ofRows
private theorem box5620_12_gram11_run56_eq : (box5620_12_gram11_run48.bind (run row5620Orientation.signs 8 0x329692a5952121905120321051a9a297)) = box5620_12_gram11_run56 := by decide +kernel

private theorem box5620_12_gram11_run : box5620_12_gram10_left.bind (run row5620Orientation.signs 64 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a29572939873906395a260328291326121903210) = box5620_12_gram11_run56 :=
  run_from_eq row5620Orientation.signs 8 56 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a29572939873906395a260328291326121903210 box5620_12_gram11_run0_eq (run_from_eq row5620Orientation.signs 8 48 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a2957293 box5620_12_gram11_run8_eq (run_from_eq row5620Orientation.signs 8 40 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a1326032326121903210 box5620_12_gram11_run16_eq (run_from_eq row5620Orientation.signs 8 32 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743 box5620_12_gram11_run24_eq (run_from_eq row5620Orientation.signs 8 24 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286 box5620_12_gram11_run32_eq (run_from_eq row5620Orientation.signs 8 16 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a1326032829195212190 box5620_12_gram11_run40_eq (run_from_eq row5620Orientation.signs 8 8 0x329692a5952121905120321051a9a297928690a57293a0839873a06390638072 box5620_12_gram11_run48_eq (box5620_12_gram11_run56_eq)))))))

def box5620_12_gram11 : Tree 12 := .close 64 0x329692a5952121905120321051a9a297928690a57293a0839873a0639063807280625062a832a13260328291952121905120321072a951a9a297329783969286a295a894a693a4937293987390638743814395a25062a132603232612190321074a972a9a397a29783969286a29572939873906395a260328291326121903210
private theorem box5620_12_gram11_checked : box5620_12_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram11_run (by decide +kernel)

private def box5620_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram10_right.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9a297a693a493729332612190a3977693))).map Grid.toRows)
private def box5620_12_gram12_run0 : Option (Grid 12) := box5620_12_gram12_run0Rows.map Grid.ofRows
private theorem box5620_12_gram12_run0_eq : (box5620_12_gram10_right.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9a297a693a493729332612190a3977693)) = box5620_12_gram12_run0 := by decide +kernel

private def box5620_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram12_run0.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9))).map Grid.toRows)
private def box5620_12_gram12_run8 : Option (Grid 12) := box5620_12_gram12_run8Rows.map Grid.ofRows
private theorem box5620_12_gram12_run8_eq : (box5620_12_gram12_run0.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9)) = box5620_12_gram12_run8 := by decide +kernel

private def box5620_12_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram12_run8.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a2957293))).map Grid.toRows)
private def box5620_12_gram12_run16 : Option (Grid 12) := box5620_12_gram12_run16Rows.map Grid.ofRows
private theorem box5620_12_gram12_run16_eq : (box5620_12_gram12_run8.bind (run row5620Orientation.signs 8 0x906360329261326121903210a2979261219072a9a2957293)) = box5620_12_gram12_run16 := by decide +kernel

private def box5620_12_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram12_run16.bind (run row5620Orientation.signs 4 0x9063603292613261))).map Grid.toRows)
private def box5620_12_gram12_run24 : Option (Grid 12) := box5620_12_gram12_run24Rows.map Grid.ofRows
private theorem box5620_12_gram12_run24_eq : (box5620_12_gram12_run16.bind (run row5620Orientation.signs 4 0x9063603292613261)) = box5620_12_gram12_run24 := by decide +kernel

private theorem box5620_12_gram12_run : box5620_12_gram10_right.bind (run row5620Orientation.signs 28 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9a297a693a493729332612190a3977693) = box5620_12_gram12_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9a297a693a493729332612190a3977693 box5620_12_gram12_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9 box5620_12_gram12_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x906360329261326121903210a2979261219072a9a2957293 box5620_12_gram12_run16_eq (box5620_12_gram12_run24_eq)))

private def box5620_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram12_run24 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram12_left : Option (Grid 12) := box5620_12_gram12_leftRows.map Grid.ofRows
private theorem box5620_12_gram12_left_eq : splitChild? row5620Orientation.signs box5620_12_gram12_run24 0 0 1 9 (36832969534167) false = box5620_12_gram12_left := by decide +kernel

private def box5620_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram12_run24 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram12_right : Option (Grid 12) := box5620_12_gram12_rightRows.map Grid.ofRows
private theorem box5620_12_gram12_right_eq : splitChild? row5620Orientation.signs box5620_12_gram12_run24 0 0 1 9 (36832969534167) true = box5620_12_gram12_right := by decide +kernel

private def box5620_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram12_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a1945062a132926190312190))).map Grid.toRows)
private def box5620_12_gram13_run0 : Option (Grid 12) := box5620_12_gram13_run0Rows.map Grid.ofRows
private theorem box5620_12_gram13_run0_eq : (box5620_12_gram12_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a1945062a132926190312190)) = box5620_12_gram13_run0 := by decide +kernel

private def box5620_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram13_run0.bind (run row5620Orientation.signs 5 0x92a5a291926195212190))).map Grid.toRows)
private def box5620_12_gram13_run8 : Option (Grid 12) := box5620_12_gram13_run8Rows.map Grid.ofRows
private theorem box5620_12_gram13_run8_eq : (box5620_12_gram13_run0.bind (run row5620Orientation.signs 5 0x92a5a291926195212190)) = box5620_12_gram13_run8 := by decide +kernel

private theorem box5620_12_gram13_run : box5620_12_gram12_left.bind (run row5620Orientation.signs 13 0x92a5a291926195212190512051a9a1945062a132926190312190) = box5620_12_gram13_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x92a5a291926195212190512051a9a1945062a132926190312190 box5620_12_gram13_run0_eq (box5620_12_gram13_run8_eq)

def box5620_12_gram13 : Tree 12 := .close 13 0x92a5a291926195212190512051a9a1945062a132926190312190
private theorem box5620_12_gram13_checked : box5620_12_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram13_run (by decide +kernel)

private def box5620_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram12_right.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a2659250626032439192613261903121903210))).map Grid.toRows)
private def box5620_12_gram14_run0 : Option (Grid 12) := box5620_12_gram14_run0Rows.map Grid.ofRows
private theorem box5620_12_gram14_run0_eq : (box5620_12_gram12_right.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a2659250626032439192613261903121903210)) = box5620_12_gram14_run0 := by decide +kernel

private def box5620_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run0.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a26592))).map Grid.toRows)
private def box5620_12_gram14_run8 : Option (Grid 12) := box5620_12_gram14_run8Rows.map Grid.ofRows
private theorem box5620_12_gram14_run8_eq : (box5620_12_gram14_run0.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a26592)) = box5620_12_gram14_run8 := by decide +kernel

private def box5620_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run8.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297))).map Grid.toRows)
private def box5620_12_gram14_run16 : Option (Grid 12) := box5620_12_gram14_run16Rows.map Grid.ofRows
private theorem box5620_12_gram14_run16_eq : (box5620_12_gram14_run8.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297)) = box5620_12_gram14_run16 := by decide +kernel

private def box5620_12_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run16.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261))).map Grid.toRows)
private def box5620_12_gram14_run24 : Option (Grid 12) := box5620_12_gram14_run24Rows.map Grid.ofRows
private theorem box5620_12_gram14_run24_eq : (box5620_12_gram14_run16.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261)) = box5620_12_gram14_run24 := by decide +kernel

private def box5620_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run24.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a295))).map Grid.toRows)
private def box5620_12_gram14_run32 : Option (Grid 12) := box5620_12_gram14_run32Rows.map Grid.ofRows
private theorem box5620_12_gram14_run32_eq : (box5620_12_gram14_run24.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a295)) = box5620_12_gram14_run32 := by decide +kernel

private def box5620_12_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run32.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521))).map Grid.toRows)
private def box5620_12_gram14_run40 : Option (Grid 12) := box5620_12_gram14_run40Rows.map Grid.ofRows
private theorem box5620_12_gram14_run40_eq : (box5620_12_gram14_run32.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521)) = box5620_12_gram14_run40 := by decide +kernel

private def box5620_12_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run40.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295))).map Grid.toRows)
private def box5620_12_gram14_run48 : Option (Grid 12) := box5620_12_gram14_run48Rows.map Grid.ofRows
private theorem box5620_12_gram14_run48_eq : (box5620_12_gram14_run40.bind (run row5620Orientation.signs 8 0x71626152713265212190321072a932a951a9a29792a590a5a295)) = box5620_12_gram14_run48 := by decide +kernel

private def box5620_12_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram14_run48.bind (run row5620Orientation.signs 5 0x71626152713265212190))).map Grid.toRows)
private def box5620_12_gram14_run56 : Option (Grid 12) := box5620_12_gram14_run56Rows.map Grid.ofRows
private theorem box5620_12_gram14_run56_eq : (box5620_12_gram14_run48.bind (run row5620Orientation.signs 5 0x71626152713265212190)) = box5620_12_gram14_run56 := by decide +kernel

private theorem box5620_12_gram14_run : box5620_12_gram12_right.bind (run row5620Orientation.signs 61 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a2659250626032439192613261903121903210) = box5620_12_gram14_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a2659250626032439192613261903121903210 box5620_12_gram14_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a26592 box5620_12_gram14_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297 box5620_12_gram14_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261 box5620_12_gram14_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a295 box5620_12_gram14_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521 box5620_12_gram14_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x71626152713265212190321072a932a951a9a29792a590a5a295 box5620_12_gram14_run48_eq (box5620_12_gram14_run56_eq)))))))

def box5620_12_gram14 : Tree 12 := .close 61 0x71626152713265212190321072a932a951a9a29792a590a5a295729395a2a0925062a152603292619521502121905120321072a951a9a297a29572936173714395a25062603292613261952121905120321074a972a951a9a297a295a4937293a1936173714395a2659250626032439192613261903121903210
private theorem box5620_12_gram14_checked : box5620_12_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram14_run (by decide +kernel)

def box5620_12_gram12 : Tree 12 := .split 28 0x906360329261326121903210a2979261219072a9a29572936173a0639063714395a26032321074a9a297a693a493729332612190a3977693 1 9 (36832969534167) box5620_12_gram13 box5620_12_gram14
private theorem box5620_12_gram12_checked : box5620_12_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram12_run box5620_12_gram12_left_eq box5620_12_gram12_right_eq box5620_12_gram13_checked box5620_12_gram14_checked

def box5620_12_gram10 : Tree 12 := .split 35 0x9063603292612190321072a9a295a293906395a260329261326121903210a295a293906395a26032926121903210a29392613261803121908396a49390639843814343919031 7 9 (-197215400650879) box5620_12_gram11 box5620_12_gram12
private theorem box5620_12_gram10_checked : box5620_12_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram10_run box5620_12_gram10_left_eq box5620_12_gram10_right_eq box5620_12_gram11_checked box5620_12_gram12_checked

private def box5620_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram9_right.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295a29395a2659292612130a3973296a293))).map Grid.toRows)
private def box5620_12_gram15_run0 : Option (Grid 12) := box5620_12_gram15_run0Rows.map Grid.ofRows
private theorem box5620_12_gram15_run0_eq : (box5620_12_gram9_right.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295a29395a2659292612130a3973296a293)) = box5620_12_gram15_run0 := by decide +kernel

private def box5620_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram15_run0.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295))).map Grid.toRows)
private def box5620_12_gram15_run8 : Option (Grid 12) := box5620_12_gram15_run8Rows.map Grid.ofRows
private theorem box5620_12_gram15_run8_eq : (box5620_12_gram15_run0.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295)) = box5620_12_gram15_run8 := by decide +kernel

private def box5620_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram15_run8.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a293))).map Grid.toRows)
private def box5620_12_gram15_run16 : Option (Grid 12) := box5620_12_gram15_run16Rows.map Grid.ofRows
private theorem box5620_12_gram15_run16_eq : (box5620_12_gram15_run8.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a293)) = box5620_12_gram15_run16 := by decide +kernel

private def box5620_12_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram15_run16.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a293))).map Grid.toRows)
private def box5620_12_gram15_run24 : Option (Grid 12) := box5620_12_gram15_run24Rows.map Grid.ofRows
private theorem box5620_12_gram15_run24_eq : (box5620_12_gram15_run16.bind (run row5620Orientation.signs 8 0x31626152513265212130532053a932a951a992a5a295a293)) = box5620_12_gram15_run24 := by decide +kernel

private def box5620_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram15_run24.bind (run row5620Orientation.signs 4 0x3162615251326521))).map Grid.toRows)
private def box5620_12_gram15_run32 : Option (Grid 12) := box5620_12_gram15_run32Rows.map Grid.ofRows
private theorem box5620_12_gram15_run32_eq : (box5620_12_gram15_run24.bind (run row5620Orientation.signs 4 0x3162615251326521)) = box5620_12_gram15_run32 := by decide +kernel

private theorem box5620_12_gram15_run : box5620_12_gram9_right.bind (run row5620Orientation.signs 36 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295a29395a2659292612130a3973296a293) = box5620_12_gram15_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295a29395a2659292612130a3973296a293 box5620_12_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295 box5620_12_gram15_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a293 box5620_12_gram15_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x31626152513265212130532053a932a951a992a5a295a293 box5620_12_gram15_run24_eq (box5620_12_gram15_run32_eq))))

def box5620_12_gram15 : Tree 12 := .close 36 0x31626152513265212130532053a932a951a992a5a295a29395a2952121305120321051a93296a2935062a13260329261213032103296a295a29395a2659292612130a3973296a293
private theorem box5620_12_gram15_checked : box5620_12_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram15_run (by decide +kernel)

def box5620_12_gram9 : Tree 12 := .split 3 0xa295a1949261 3 9 (-149302714259704) box5620_12_gram10 box5620_12_gram15
private theorem box5620_12_gram9_checked : box5620_12_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram9_run box5620_12_gram9_left_eq box5620_12_gram9_right_eq box5620_12_gram10_checked box5620_12_gram15_checked

private def box5620_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram8_right.bind (run row5620Orientation.signs 2 0x80318194))).map Grid.toRows)
private def box5620_12_gram16_run0 : Option (Grid 12) := box5620_12_gram16_run0Rows.map Grid.ofRows
private theorem box5620_12_gram16_run0_eq : (box5620_12_gram8_right.bind (run row5620Orientation.signs 2 0x80318194)) = box5620_12_gram16_run0 := by decide +kernel

private theorem box5620_12_gram16_run : box5620_12_gram8_right.bind (run row5620Orientation.signs 2 0x80318194) = box5620_12_gram16_run0 :=
  box5620_12_gram16_run0_eq

private def box5620_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram16_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram16_left : Option (Grid 12) := box5620_12_gram16_leftRows.map Grid.ofRows
private theorem box5620_12_gram16_left_eq : splitChild? row5620Orientation.signs box5620_12_gram16_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram16_left := by decide +kernel

private def box5620_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram16_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram16_right : Option (Grid 12) := box5620_12_gram16_rightRows.map Grid.ofRows
private theorem box5620_12_gram16_right_eq : splitChild? row5620Orientation.signs box5620_12_gram16_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram16_right := by decide +kernel

private def box5620_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram16_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031))).map Grid.toRows)
private def box5620_12_gram17_run0 : Option (Grid 12) := box5620_12_gram17_run0Rows.map Grid.ofRows
private theorem box5620_12_gram17_run0_eq : (box5620_12_gram16_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031)) = box5620_12_gram17_run0 := by decide +kernel

private def box5620_12_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram17_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291))).map Grid.toRows)
private def box5620_12_gram17_run8 : Option (Grid 12) := box5620_12_gram17_run8Rows.map Grid.ofRows
private theorem box5620_12_gram17_run8_eq : (box5620_12_gram17_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291)) = box5620_12_gram17_run8 := by decide +kernel

private def box5620_12_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram17_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291))).map Grid.toRows)
private def box5620_12_gram17_run16 : Option (Grid 12) := box5620_12_gram17_run16Rows.map Grid.ofRows
private theorem box5620_12_gram17_run16_eq : (box5620_12_gram17_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291)) = box5620_12_gram17_run16 := by decide +kernel

private def box5620_12_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram17_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396))).map Grid.toRows)
private def box5620_12_gram17_run24 : Option (Grid 12) := box5620_12_gram17_run24Rows.map Grid.ofRows
private theorem box5620_12_gram17_run24_eq : (box5620_12_gram17_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396)) = box5620_12_gram17_run24 := by decide +kernel

private def box5620_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram17_run24.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_12_gram17_run32 : Option (Grid 12) := box5620_12_gram17_run32Rows.map Grid.ofRows
private theorem box5620_12_gram17_run32_eq : (box5620_12_gram17_run24.bind (run row5620Orientation.signs 1 0x3120)) = box5620_12_gram17_run32 := by decide +kernel

private theorem box5620_12_gram17_run : box5620_12_gram16_left.bind (run row5620Orientation.signs 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031) = box5620_12_gram17_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031 box5620_12_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291 box5620_12_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984132408130839632969286829481944283408380628291 box5620_12_gram17_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841324081308396 box5620_12_gram17_run24_eq (box5620_12_gram17_run32_eq))))

def box5620_12_gram17 : Tree 12 := .close 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031
private theorem box5620_12_gram17_checked : box5620_12_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram17_run (by decide +kernel)

private def box5620_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram16_right.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130a3978396329692868194a29382939873))).map Grid.toRows)
private def box5620_12_gram18_run0 : Option (Grid 12) := box5620_12_gram18_run0Rows.map Grid.ofRows
private theorem box5620_12_gram18_run0_eq : (box5620_12_gram16_right.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130a3978396329692868194a29382939873)) = box5620_12_gram18_run0 := by decide +kernel

private def box5620_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run0.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130))).map Grid.toRows)
private def box5620_12_gram18_run8 : Option (Grid 12) := box5620_12_gram18_run8Rows.map Grid.ofRows
private theorem box5620_12_gram18_run8_eq : (box5620_12_gram18_run0.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130)) = box5620_12_gram18_run8 := by decide +kernel

private def box5620_12_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run8.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a2958194983282912130321032969286819498739832))).map Grid.toRows)
private def box5620_12_gram18_run16 : Option (Grid 12) := box5620_12_gram18_run16Rows.map Grid.ofRows
private theorem box5620_12_gram18_run16_eq : (box5620_12_gram18_run8.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a2958194983282912130321032969286819498739832)) = box5620_12_gram18_run16 := by decide +kernel

private def box5620_12_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run16.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a29581949832))).map Grid.toRows)
private def box5620_12_gram18_run24 : Option (Grid 12) := box5620_12_gram18_run24Rows.map Grid.ofRows
private theorem box5620_12_gram18_run24_eq : (box5620_12_gram18_run16.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a29581949832)) = box5620_12_gram18_run24 := by decide +kernel

private def box5620_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run24.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a2))).map Grid.toRows)
private def box5620_12_gram18_run32 : Option (Grid 12) := box5620_12_gram18_run32Rows.map Grid.ofRows
private theorem box5620_12_gram18_run32_eq : (box5620_12_gram18_run24.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a2)) = box5620_12_gram18_run32 := by decide +kernel

private def box5620_12_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run32.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a2983282912130))).map Grid.toRows)
private def box5620_12_gram18_run40 : Option (Grid 12) := box5620_12_gram18_run40Rows.map Grid.ofRows
private theorem box5620_12_gram18_run40_eq : (box5620_12_gram18_run32.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a2983282912130)) = box5620_12_gram18_run40 := by decide +kernel

private def box5620_12_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run40.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286))).map Grid.toRows)
private def box5620_12_gram18_run48 : Option (Grid 12) := box5620_12_gram18_run48Rows.map Grid.ofRows
private theorem box5620_12_gram18_run48_eq : (box5620_12_gram18_run40.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286)) = box5620_12_gram18_run48 := by decide +kernel

private def box5620_12_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run48.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a2939873))).map Grid.toRows)
private def box5620_12_gram18_run56 : Option (Grid 12) := box5620_12_gram18_run56Rows.map Grid.ofRows
private theorem box5620_12_gram18_run56_eq : (box5620_12_gram18_run48.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a2939873)) = box5620_12_gram18_run56 := by decide +kernel

private def box5620_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run56.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a26592983282912130))).map Grid.toRows)
private def box5620_12_gram18_run64 : Option (Grid 12) := box5620_12_gram18_run64Rows.map Grid.ofRows
private theorem box5620_12_gram18_run64_eq : (box5620_12_gram18_run56.bind (run row5620Orientation.signs 8 0x839632969286a2958194a293987395a26592983282912130)) = box5620_12_gram18_run64 := by decide +kernel

private def box5620_12_gram18_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_run64.bind (run row5620Orientation.signs 4 0x839632969286a295))).map Grid.toRows)
private def box5620_12_gram18_run72 : Option (Grid 12) := box5620_12_gram18_run72Rows.map Grid.ofRows
private theorem box5620_12_gram18_run72_eq : (box5620_12_gram18_run64.bind (run row5620Orientation.signs 4 0x839632969286a295)) = box5620_12_gram18_run72 := by decide +kernel

private theorem box5620_12_gram18_run : box5620_12_gram16_right.bind (run row5620Orientation.signs 76 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130a3978396329692868194a29382939873) = box5620_12_gram18_run72 :=
  run_from_eq row5620Orientation.signs 8 68 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130a3978396329692868194a29382939873 box5620_12_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 60 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130 box5620_12_gram18_run8_eq (run_from_eq row5620Orientation.signs 8 52 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a2958194983282912130321032969286819498739832 box5620_12_gram18_run16_eq (run_from_eq row5620Orientation.signs 8 44 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a29581949832 box5620_12_gram18_run24_eq (run_from_eq row5620Orientation.signs 8 36 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a2 box5620_12_gram18_run32_eq (run_from_eq row5620Orientation.signs 8 28 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a2983282912130 box5620_12_gram18_run40_eq (run_from_eq row5620Orientation.signs 8 20 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286 box5620_12_gram18_run48_eq (run_from_eq row5620Orientation.signs 8 12 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a2939873 box5620_12_gram18_run56_eq (run_from_eq row5620Orientation.signs 8 4 0x839632969286a2958194a293987395a26592983282912130 box5620_12_gram18_run64_eq (box5620_12_gram18_run72_eq)))))))))

private def box5620_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram18_run72 0 0 7 9 (-197215400650879) false).map Grid.toRows)
private def box5620_12_gram18_left : Option (Grid 12) := box5620_12_gram18_leftRows.map Grid.ofRows
private theorem box5620_12_gram18_left_eq : splitChild? row5620Orientation.signs box5620_12_gram18_run72 0 0 7 9 (-197215400650879) false = box5620_12_gram18_left := by decide +kernel

private def box5620_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram18_run72 0 0 7 9 (-197215400650879) true).map Grid.toRows)
private def box5620_12_gram18_right : Option (Grid 12) := box5620_12_gram18_rightRows.map Grid.ofRows
private theorem box5620_12_gram18_right_eq : splitChild? row5620Orientation.signs box5620_12_gram18_run72 0 0 7 9 (-197215400650879) true = box5620_12_gram18_right := by decide +kernel

private def box5620_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_left.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a397839632969286a893987350629832a13260328291))).map Grid.toRows)
private def box5620_12_gram19_run0 : Option (Grid 12) := box5620_12_gram19_run0Rows.map Grid.ofRows
private theorem box5620_12_gram19_run0_eq : (box5620_12_gram18_left.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a397839632969286a893987350629832a13260328291)) = box5620_12_gram19_run0 := by decide +kernel

private def box5620_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram19_run0.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a39783963296))).map Grid.toRows)
private def box5620_12_gram19_run8 : Option (Grid 12) := box5620_12_gram19_run8Rows.map Grid.ofRows
private theorem box5620_12_gram19_run8_eq : (box5620_12_gram19_run0.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a39783963296)) = box5620_12_gram19_run8 := by decide +kernel

private def box5620_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram19_run8.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132))).map Grid.toRows)
private def box5620_12_gram19_run16 : Option (Grid 12) := box5620_12_gram19_run16Rows.map Grid.ofRows
private theorem box5620_12_gram19_run16_eq : (box5620_12_gram19_run8.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132)) = box5620_12_gram19_run16 := by decide +kernel

private def box5620_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram19_run16.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893))).map Grid.toRows)
private def box5620_12_gram19_run24 : Option (Grid 12) := box5620_12_gram19_run24Rows.map Grid.ofRows
private theorem box5620_12_gram19_run24_eq : (box5620_12_gram19_run16.bind (run row5620Orientation.signs 8 0x87212130321072a932a971a992a5a295819498a387a3a893)) = box5620_12_gram19_run24 := by decide +kernel

private def box5620_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram19_run24.bind (run row5620Orientation.signs 4 0x87212130321072a9))).map Grid.toRows)
private def box5620_12_gram19_run32 : Option (Grid 12) := box5620_12_gram19_run32Rows.map Grid.ofRows
private theorem box5620_12_gram19_run32_eq : (box5620_12_gram19_run24.bind (run row5620Orientation.signs 4 0x87212130321072a9)) = box5620_12_gram19_run32 := by decide +kernel

private theorem box5620_12_gram19_run : box5620_12_gram18_left.bind (run row5620Orientation.signs 36 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a397839632969286a893987350629832a13260328291) = box5620_12_gram19_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a397839632969286a893987350629832a13260328291 box5620_12_gram19_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a39783963296 box5620_12_gram19_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132 box5620_12_gram19_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x87212130321072a932a971a992a5a295819498a387a3a893 box5620_12_gram19_run24_eq (box5620_12_gram19_run32_eq))))

def box5620_12_gram19 : Tree 12 := .close 36 0x87212130321072a932a971a992a5a295819498a387a3a893a2937293a873987395a28162a832a132952121305120321051a9a397839632969286a893987350629832a13260328291
private theorem box5620_12_gram19_checked : box5620_12_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram19_run (by decide +kernel)

private def box5620_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram18_right.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793a293987395a265929832829121303210))).map Grid.toRows)
private def box5620_12_gram20_run0 : Option (Grid 12) := box5620_12_gram20_run0Rows.map Grid.ofRows
private theorem box5620_12_gram20_run0_eq : (box5620_12_gram18_right.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793a293987395a265929832829121303210)) = box5620_12_gram20_run0 := by decide +kernel

private def box5620_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run0.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793))).map Grid.toRows)
private def box5620_12_gram20_run8 : Option (Grid 12) := box5620_12_gram20_run8Rows.map Grid.ofRows
private theorem box5620_12_gram20_run8_eq : (box5620_12_gram20_run0.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793)) = box5620_12_gram20_run8 := by decide +kernel

private def box5620_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run8.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210))).map Grid.toRows)
private def box5620_12_gram20_run16 : Option (Grid 12) := box5620_12_gram20_run16Rows.map Grid.ofRows
private theorem box5620_12_gram20_run16_eq : (box5620_12_gram20_run8.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210)) = box5620_12_gram20_run16 := by decide +kernel

private def box5620_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run16.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a8739873))).map Grid.toRows)
private def box5620_12_gram20_run24 : Option (Grid 12) := box5620_12_gram20_run24Rows.map Grid.ofRows
private theorem box5620_12_gram20_run24_eq : (box5620_12_gram20_run16.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a8739873)) = box5620_12_gram20_run24 := by decide +kernel

private def box5620_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run24.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286))).map Grid.toRows)
private def box5620_12_gram20_run32 : Option (Grid 12) := box5620_12_gram20_run32Rows.map Grid.ofRows
private theorem box5620_12_gram20_run32_eq : (box5620_12_gram20_run24.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286)) = box5620_12_gram20_run32 := by decide +kernel

private def box5620_12_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run32.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a13295212130))).map Grid.toRows)
private def box5620_12_gram20_run40 : Option (Grid 12) := box5620_12_gram20_run40Rows.map Grid.ofRows
private theorem box5620_12_gram20_run40_eq : (box5620_12_gram20_run32.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a13295212130)) = box5620_12_gram20_run40 := by decide +kernel

private def box5620_12_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run40.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293))).map Grid.toRows)
private def box5620_12_gram20_run48 : Option (Grid 12) := box5620_12_gram20_run48Rows.map Grid.ofRows
private theorem box5620_12_gram20_run48_eq : (box5620_12_gram20_run40.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293)) = box5620_12_gram20_run48 := by decide +kernel

private def box5620_12_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run48.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9))).map Grid.toRows)
private def box5620_12_gram20_run56 : Option (Grid 12) := box5620_12_gram20_run56Rows.map Grid.ofRows
private theorem box5620_12_gram20_run56_eq : (box5620_12_gram20_run48.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9)) = box5620_12_gram20_run56 := by decide +kernel

private def box5620_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram20_run56.bind (run row5620Orientation.signs 5 0x72a9a2b592a5b293a293))).map Grid.toRows)
private def box5620_12_gram20_run64 : Option (Grid 12) := box5620_12_gram20_run64Rows.map Grid.ofRows
private theorem box5620_12_gram20_run64_eq : (box5620_12_gram20_run56.bind (run row5620Orientation.signs 5 0x72a9a2b592a5b293a293)) = box5620_12_gram20_run64 := by decide +kernel

private theorem box5620_12_gram20_run : box5620_12_gram18_right.bind (run row5620Orientation.signs 69 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793a293987395a265929832829121303210) = box5620_12_gram20_run64 :=
  run_from_eq row5620Orientation.signs 8 61 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793a293987395a265929832829121303210 box5620_12_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 53 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793 box5620_12_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 45 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210 box5620_12_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 37 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a8739873 box5620_12_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 29 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286 box5620_12_gram20_run32_eq (run_from_eq row5620Orientation.signs 8 21 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a13295212130 box5620_12_gram20_run40_eq (run_from_eq row5620Orientation.signs 8 13 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293 box5620_12_gram20_run48_eq (run_from_eq row5620Orientation.signs 8 5 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9 box5620_12_gram20_run56_eq (box5620_12_gram20_run64_eq))))))))

def box5620_12_gram20 : Tree 12 := .close 69 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3b293a293ba739873a1635062a832a132952121305120321051a9b9a7b387839632969286a29598a387a3a693a293ba73a873987395a265925062a832a132603221303210a397b387839632969286a295a8938793a293987395a265929832829121303210
private theorem box5620_12_gram20_checked : box5620_12_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram20_run (by decide +kernel)

def box5620_12_gram18 : Tree 12 := .split 76 0x839632969286a2958194a293987395a265929832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194a293987395a29832829121303210839632969286a2958194987395a298328291213032108396a295819498328291213032103296928681949873983282912130321083963296928698732130a3978396329692868194a29382939873 7 9 (-197215400650879) box5620_12_gram19 box5620_12_gram20
private theorem box5620_12_gram18_checked : box5620_12_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram18_run box5620_12_gram18_left_eq box5620_12_gram18_right_eq box5620_12_gram19_checked box5620_12_gram20_checked

def box5620_12_gram16 : Tree 12 := .split 2 0x80318194 3 9 (-149302714259704) box5620_12_gram17 box5620_12_gram18
private theorem box5620_12_gram16_checked : box5620_12_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram16_run box5620_12_gram16_left_eq box5620_12_gram16_right_eq box5620_12_gram17_checked box5620_12_gram18_checked

def box5620_12_gram8 : Tree 12 := .split 2 0xa193a397 1 9 (47077777583876) box5620_12_gram9 box5620_12_gram16
theorem box5620_12_gram8_checked : box5620_12_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram8_run box5620_12_gram8_left_eq box5620_12_gram8_right_eq box5620_12_gram9_checked box5620_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
