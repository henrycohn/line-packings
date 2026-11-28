module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram321_right.bind (run row27686Orientation.signs 4 0x3270703232707031))).map Grid.toRows)
private def box27686_1_gram349_run0 : Option (Grid 12) := box27686_1_gram349_run0Rows.map Grid.ofRows
private theorem box27686_1_gram349_run0_eq : (box27686_1_gram321_right.bind (run row27686Orientation.signs 4 0x3270703232707031)) = box27686_1_gram349_run0 := by decide +kernel

private theorem box27686_1_gram349_run : box27686_1_gram321_right.bind (run row27686Orientation.signs 4 0x3270703232707031) = box27686_1_gram349_run0 :=
  box27686_1_gram349_run0_eq

private def box27686_1_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram349_run0 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram349_left : Option (Grid 12) := box27686_1_gram349_leftRows.map Grid.ofRows
private theorem box27686_1_gram349_left_eq : splitChild? row27686Orientation.signs box27686_1_gram349_run0 0 0 1 10 (61648127543458) false = box27686_1_gram349_left := by decide +kernel

private def box27686_1_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram349_run0 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram349_right : Option (Grid 12) := box27686_1_gram349_rightRows.map Grid.ofRows
private theorem box27686_1_gram349_right_eq : splitChild? row27686Orientation.signs box27686_1_gram349_run0 0 0 1 10 (61648127543458) true = box27686_1_gram349_right := by decide +kernel

private def box27686_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram349_left.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217387a1213032108173217387a132108173217387a12130))).map Grid.toRows)
private def box27686_1_gram350_run0 : Option (Grid 12) := box27686_1_gram350_run0Rows.map Grid.ofRows
private theorem box27686_1_gram350_run0_eq : (box27686_1_gram349_left.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217387a1213032108173217387a132108173217387a12130)) = box27686_1_gram350_run0 := by decide +kernel

private theorem box27686_1_gram350_run : box27686_1_gram349_left.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217387a1213032108173217387a132108173217387a12130) = box27686_1_gram350_run0 :=
  box27686_1_gram350_run0_eq

private def box27686_1_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram350_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram350_left : Option (Grid 12) := box27686_1_gram350_leftRows.map Grid.ofRows
private theorem box27686_1_gram350_left_eq : splitChild? row27686Orientation.signs box27686_1_gram350_run0 0 0 3 7 (34148023756720) false = box27686_1_gram350_left := by decide +kernel

private def box27686_1_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram350_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram350_right : Option (Grid 12) := box27686_1_gram350_rightRows.map Grid.ofRows
private theorem box27686_1_gram350_right_eq : splitChild? row27686Orientation.signs box27686_1_gram350_run0 0 0 3 7 (34148023756720) true = box27686_1_gram350_right := by decide +kernel

private def box27686_1_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram350_left.bind (run row27686Orientation.signs 32 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a14391809140819731903184909180213098103210719491749783217380737132703287a191802130981032109174978381732173807363727132703287a19830213032108173217380737032703121303210))).map Grid.toRows)
private def box27686_1_gram351_run0 : Option (Grid 12) := box27686_1_gram351_run0Rows.map Grid.ofRows
private theorem box27686_1_gram351_run0_eq : (box27686_1_gram350_left.bind (run row27686Orientation.signs 32 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a14391809140819731903184909180213098103210719491749783217380737132703287a191802130981032109174978381732173807363727132703287a19830213032108173217380737032703121303210)) = box27686_1_gram351_run0 := by decide +kernel

private def box27686_1_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram351_run0.bind (run row27686Orientation.signs 32 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a1439180914081973190318490918021309810))).map Grid.toRows)
private def box27686_1_gram351_run32 : Option (Grid 12) := box27686_1_gram351_run32Rows.map Grid.ofRows
private theorem box27686_1_gram351_run32_eq : (box27686_1_gram351_run0.bind (run row27686Orientation.signs 32 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a1439180914081973190318490918021309810)) = box27686_1_gram351_run32 := by decide +kernel

private def box27686_1_gram351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram351_run32.bind (run row27686Orientation.signs 25 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081))).map Grid.toRows)
private def box27686_1_gram351_run64 : Option (Grid 12) := box27686_1_gram351_run64Rows.map Grid.ofRows
private theorem box27686_1_gram351_run64_eq : (box27686_1_gram351_run32.bind (run row27686Orientation.signs 25 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081)) = box27686_1_gram351_run64 := by decide +kernel

private theorem box27686_1_gram351_run : box27686_1_gram350_left.bind (run row27686Orientation.signs 89 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a14391809140819731903184909180213098103210719491749783217380737132703287a191802130981032109174978381732173807363727132703287a19830213032108173217380737032703121303210) = box27686_1_gram351_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a14391809140819731903184909180213098103210719491749783217380737132703287a191802130981032109174978381732173807363727132703287a19830213032108173217380737032703121303210 box27686_1_gram351_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a1439180914081973190318490918021309810 box27686_1_gram351_run32_eq (box27686_1_gram351_run64_eq))

def box27686_1_gram351 : Tree 12 := .close 89 0x86406420641086b996b842876187608782b6b28386738173967264726372607276328032703287a192a184918091a9814081a971a271827197414231703184909180823021309810321063b8b3984387719491749783817321738073713287a14391809140819731903184909180213098103210719491749783217380737132703287a191802130981032109174978381732173807363727132703287a19830213032108173217380737032703121303210
private theorem box27686_1_gram351_checked : box27686_1_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram350_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram351_run (by decide +kernel)

private def box27686_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram350_right.bind (run row27686Orientation.signs 3 0x817380737032))).map Grid.toRows)
private def box27686_1_gram352_run0 : Option (Grid 12) := box27686_1_gram352_run0Rows.map Grid.ofRows
private theorem box27686_1_gram352_run0_eq : (box27686_1_gram350_right.bind (run row27686Orientation.signs 3 0x817380737032)) = box27686_1_gram352_run0 := by decide +kernel

private theorem box27686_1_gram352_run : box27686_1_gram350_right.bind (run row27686Orientation.signs 3 0x817380737032) = box27686_1_gram352_run0 :=
  box27686_1_gram352_run0_eq

private def box27686_1_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram352_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram352_left : Option (Grid 12) := box27686_1_gram352_leftRows.map Grid.ofRows
private theorem box27686_1_gram352_left_eq : splitChild? row27686Orientation.signs box27686_1_gram352_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram352_left := by decide +kernel

private def box27686_1_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram352_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram352_right : Option (Grid 12) := box27686_1_gram352_rightRows.map Grid.ofRows
private theorem box27686_1_gram352_right_eq : splitChild? row27686Orientation.signs box27686_1_gram352_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram352_right := by decide +kernel

private def box27686_1_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram352_left.bind (run row27686Orientation.signs 14 0x71a8817487418490981084a791749783807387a1a471847170319830))).map Grid.toRows)
private def box27686_1_gram353_run0 : Option (Grid 12) := box27686_1_gram353_run0Rows.map Grid.ofRows
private theorem box27686_1_gram353_run0_eq : (box27686_1_gram352_left.bind (run row27686Orientation.signs 14 0x71a8817487418490981084a791749783807387a1a471847170319830)) = box27686_1_gram353_run0 := by decide +kernel

private theorem box27686_1_gram353_run : box27686_1_gram352_left.bind (run row27686Orientation.signs 14 0x71a8817487418490981084a791749783807387a1a471847170319830) = box27686_1_gram353_run0 :=
  box27686_1_gram353_run0_eq

def box27686_1_gram353 : Tree 12 := .close 14 0x71a8817487418490981084a791749783807387a1a471847170319830
private theorem box27686_1_gram353_checked : box27686_1_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram353_run (by decide +kernel)

private def box27686_1_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram352_right.bind (run row27686Orientation.signs 18 0x63722130321076536372213032102130321021733210817321737653637287a175a17031))).map Grid.toRows)
private def box27686_1_gram354_run0 : Option (Grid 12) := box27686_1_gram354_run0Rows.map Grid.ofRows
private theorem box27686_1_gram354_run0_eq : (box27686_1_gram352_right.bind (run row27686Orientation.signs 18 0x63722130321076536372213032102130321021733210817321737653637287a175a17031)) = box27686_1_gram354_run0 := by decide +kernel

private theorem box27686_1_gram354_run : box27686_1_gram352_right.bind (run row27686Orientation.signs 18 0x63722130321076536372213032102130321021733210817321737653637287a175a17031) = box27686_1_gram354_run0 :=
  box27686_1_gram354_run0_eq

private def box27686_1_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram354_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram354_left : Option (Grid 12) := box27686_1_gram354_leftRows.map Grid.ofRows
private theorem box27686_1_gram354_left_eq : splitChild? row27686Orientation.signs box27686_1_gram354_run0 0 0 1 10 (37896595626460) false = box27686_1_gram354_left := by decide +kernel

private def box27686_1_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram354_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram354_right : Option (Grid 12) := box27686_1_gram354_rightRows.map Grid.ofRows
private theorem box27686_1_gram354_right_eq : splitChild? row27686Orientation.signs box27686_1_gram354_run0 0 0 1 10 (37896595626460) true = box27686_1_gram354_right := by decide +kernel

private def box27686_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram354_left.bind (run row27686Orientation.signs 23 0xb286b283867382736372b362763232106387218782b6b2838673637276326371b3a861878273765387a175a1a371))).map Grid.toRows)
private def box27686_1_gram355_run0 : Option (Grid 12) := box27686_1_gram355_run0Rows.map Grid.ofRows
private theorem box27686_1_gram355_run0_eq : (box27686_1_gram354_left.bind (run row27686Orientation.signs 23 0xb286b283867382736372b362763232106387218782b6b2838673637276326371b3a861878273765387a175a1a371)) = box27686_1_gram355_run0 := by decide +kernel

private theorem box27686_1_gram355_run : box27686_1_gram354_left.bind (run row27686Orientation.signs 23 0xb286b283867382736372b362763232106387218782b6b2838673637276326371b3a861878273765387a175a1a371) = box27686_1_gram355_run0 :=
  box27686_1_gram355_run0_eq

def box27686_1_gram355 : Tree 12 := .close 23 0xb286b283867382736372b362763232106387218782b6b2838673637276326371b3a861878273765387a175a1a371
private theorem box27686_1_gram355_checked : box27686_1_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram355_run (by decide +kernel)

private def box27686_1_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram354_right.bind (run row27686Orientation.signs 30 0x632132106387218661758673763263a861826352a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271))).map Grid.toRows)
private def box27686_1_gram356_run0 : Option (Grid 12) := box27686_1_gram356_run0Rows.map Grid.ofRows
private theorem box27686_1_gram356_run0_eq : (box27686_1_gram354_right.bind (run row27686Orientation.signs 30 0x632132106387218661758673763263a861826352a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271)) = box27686_1_gram356_run0 := by decide +kernel

private theorem box27686_1_gram356_run : box27686_1_gram354_right.bind (run row27686Orientation.signs 30 0x632132106387218661758673763263a861826352a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271) = box27686_1_gram356_run0 :=
  box27686_1_gram356_run0_eq

def box27686_1_gram356 : Tree 12 := .close 30 0x632132106387218661758673763263a861826352a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271
private theorem box27686_1_gram356_checked : box27686_1_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram356_run (by decide +kernel)

def box27686_1_gram354 : Tree 12 := .split 18 0x63722130321076536372213032102130321021733210817321737653637287a175a17031 1 10 (37896595626460) box27686_1_gram355 box27686_1_gram356
private theorem box27686_1_gram354_checked : box27686_1_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram354_run box27686_1_gram354_left_eq box27686_1_gram354_right_eq box27686_1_gram355_checked box27686_1_gram356_checked

def box27686_1_gram352 : Tree 12 := .split 3 0x817380737032 1 7 (-37896595626460) box27686_1_gram353 box27686_1_gram354
private theorem box27686_1_gram352_checked : box27686_1_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram352_run box27686_1_gram352_left_eq box27686_1_gram352_right_eq box27686_1_gram353_checked box27686_1_gram354_checked

def box27686_1_gram350 : Tree 12 := .split 27 0x217321303210217321303210217321303210217321303210217321303210217387a1213032108173217387a132108173217387a12130 3 7 (34148023756720) box27686_1_gram351 box27686_1_gram352
private theorem box27686_1_gram350_checked : box27686_1_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram350_run box27686_1_gram350_left_eq box27686_1_gram350_right_eq box27686_1_gram351_checked box27686_1_gram352_checked

private def box27686_1_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_1_gram357_run0 : Option (Grid 12) := box27686_1_gram357_run0Rows.map Grid.ofRows
private theorem box27686_1_gram357_run0_eq : (box27686_1_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_1_gram357_run0 := by decide +kernel

private theorem box27686_1_gram357_run : box27686_1_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_1_gram357_run0 :=
  box27686_1_gram357_run0_eq

private def box27686_1_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram357_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram357_left : Option (Grid 12) := box27686_1_gram357_leftRows.map Grid.ofRows
private theorem box27686_1_gram357_left_eq : splitChild? row27686Orientation.signs box27686_1_gram357_run0 0 0 3 7 (34148023756720) false = box27686_1_gram357_left := by decide +kernel

private def box27686_1_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram357_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram357_right : Option (Grid 12) := box27686_1_gram357_rightRows.map Grid.ofRows
private theorem box27686_1_gram357_right_eq : splitChild? row27686Orientation.signs box27686_1_gram357_run0 0 0 3 7 (34148023756720) true = box27686_1_gram357_right := by decide +kernel

private def box27686_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram357_left.bind (run row27686Orientation.signs 27 0x713275a12130321021732130321021732130321021737132703221303210217321303210213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_1_gram358_run0 : Option (Grid 12) := box27686_1_gram358_run0Rows.map Grid.ofRows
private theorem box27686_1_gram358_run0_eq : (box27686_1_gram357_left.bind (run row27686Orientation.signs 27 0x713275a12130321021732130321021732130321021737132703221303210217321303210213032102173213032102173213032102173)) = box27686_1_gram358_run0 := by decide +kernel

private theorem box27686_1_gram358_run : box27686_1_gram357_left.bind (run row27686Orientation.signs 27 0x713275a12130321021732130321021732130321021737132703221303210217321303210213032102173213032102173213032102173) = box27686_1_gram358_run0 :=
  box27686_1_gram358_run0_eq

private def box27686_1_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram358_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram358_left : Option (Grid 12) := box27686_1_gram358_leftRows.map Grid.ofRows
private theorem box27686_1_gram358_left_eq : splitChild? row27686Orientation.signs box27686_1_gram358_run0 0 0 1 10 (85399659460456) false = box27686_1_gram358_left := by decide +kernel

private def box27686_1_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram358_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram358_right : Option (Grid 12) := box27686_1_gram358_rightRows.map Grid.ofRows
private theorem box27686_1_gram358_right_eq : splitChild? row27686Orientation.signs box27686_1_gram358_run0 0 0 1 10 (85399659460456) true = box27686_1_gram358_right := by decide +kernel

private def box27686_1_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram358_left.bind (run row27686Orientation.signs 32 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180981091749783807387a186219810917497838273817380736352615287a1984084a752738173807387a185a18571847153718173637287a175a1a471a3717031))).map Grid.toRows)
private def box27686_1_gram359_run0 : Option (Grid 12) := box27686_1_gram359_run0Rows.map Grid.ofRows
private theorem box27686_1_gram359_run0_eq : (box27686_1_gram358_left.bind (run row27686Orientation.signs 32 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180981091749783807387a186219810917497838273817380736352615287a1984084a752738173807387a185a18571847153718173637287a175a1a471a3717031)) = box27686_1_gram359_run0 := by decide +kernel

private def box27686_1_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram359_run0.bind (run row27686Orientation.signs 16 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180))).map Grid.toRows)
private def box27686_1_gram359_run32 : Option (Grid 12) := box27686_1_gram359_run32Rows.map Grid.ofRows
private theorem box27686_1_gram359_run32_eq : (box27686_1_gram359_run0.bind (run row27686Orientation.signs 16 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180)) = box27686_1_gram359_run32 := by decide +kernel

private theorem box27686_1_gram359_run : box27686_1_gram358_left.bind (run row27686Orientation.signs 48 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180981091749783807387a186219810917497838273817380736352615287a1984084a752738173807387a185a18571847153718173637287a175a1a471a3717031) = box27686_1_gram359_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180981091749783807387a186219810917497838273817380736352615287a1984084a752738173807387a185a18571847153718173637287a175a1a471a3717031 box27686_1_gram359_run0_eq (box27686_1_gram359_run32_eq)

def box27686_1_gram359 : Tree 12 := .close 48 0x61a5a685a675a6738573617375635362763275a163b996b8b398719497839180981091749783807387a186219810917497838273817380736352615287a1984084a752738173807387a185a18571847153718173637287a175a1a471a3717031
private theorem box27686_1_gram359_checked : box27686_1_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram359_run (by decide +kernel)

private def box27686_1_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram358_right.bind (run row27686Orientation.signs 32 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173a382873287a18261a621862161a5817387a1a62161a58273817387a1a62161a58173a653635287a15371a27352738173637287a175a1a471a371537170313210))).map Grid.toRows)
private def box27686_1_gram360_run0 : Option (Grid 12) := box27686_1_gram360_run0Rows.map Grid.ofRows
private theorem box27686_1_gram360_run0_eq : (box27686_1_gram358_right.bind (run row27686Orientation.signs 32 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173a382873287a18261a621862161a5817387a1a62161a58273817387a1a62161a58173a653635287a15371a27352738173637287a175a1a471a371537170313210)) = box27686_1_gram360_run0 := by decide +kernel

private def box27686_1_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram360_run0.bind (run row27686Orientation.signs 32 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173))).map Grid.toRows)
private def box27686_1_gram360_run32 : Option (Grid 12) := box27686_1_gram360_run32Rows.map Grid.ofRows
private theorem box27686_1_gram360_run32_eq : (box27686_1_gram360_run0.bind (run row27686Orientation.signs 32 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173)) = box27686_1_gram360_run32 := by decide +kernel

private def box27686_1_gram360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram360_run32.bind (run row27686Orientation.signs 17 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3))).map Grid.toRows)
private def box27686_1_gram360_run64 : Option (Grid 12) := box27686_1_gram360_run64Rows.map Grid.ofRows
private theorem box27686_1_gram360_run64_eq : (box27686_1_gram360_run32.bind (run row27686Orientation.signs 17 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3)) = box27686_1_gram360_run64 := by decide +kernel

private theorem box27686_1_gram360_run : box27686_1_gram358_right.bind (run row27686Orientation.signs 81 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173a382873287a18261a621862161a5817387a1a62161a58273817387a1a62161a58173a653635287a15371a27352738173637287a175a1a471a371537170313210) = box27686_1_gram360_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173a382873287a18261a621862161a5817387a1a62161a58273817387a1a62161a58173a653635287a15371a27352738173637287a175a1a471a371537170313210 box27686_1_gram360_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173 box27686_1_gram360_run32_eq (box27686_1_gram360_run64_eq))

def box27686_1_gram360 : Tree 12 := .close 81 0x968198619631862163216190916021309610321096b863b8218661a5b375917475a3b78397838273a3826072873287a176818261a6218621a321984084a7b58661a58573a273827381738073a382873287a184718261a621862161a5a27382738173a382873287a18261a621862161a5817387a1a62161a58273817387a1a62161a58173a653635287a15371a27352738173637287a175a1a471a371537170313210
private theorem box27686_1_gram360_checked : box27686_1_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram360_run (by decide +kernel)

def box27686_1_gram358 : Tree 12 := .split 27 0x713275a12130321021732130321021732130321021737132703221303210217321303210213032102173213032102173213032102173 1 10 (85399659460456) box27686_1_gram359 box27686_1_gram360
private theorem box27686_1_gram358_checked : box27686_1_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram358_run box27686_1_gram358_left_eq box27686_1_gram358_right_eq box27686_1_gram359_checked box27686_1_gram360_checked

private def box27686_1_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram357_right.bind (run row27686Orientation.signs 5 0x21303210217332102173))).map Grid.toRows)
private def box27686_1_gram361_run0 : Option (Grid 12) := box27686_1_gram361_run0Rows.map Grid.ofRows
private theorem box27686_1_gram361_run0_eq : (box27686_1_gram357_right.bind (run row27686Orientation.signs 5 0x21303210217332102173)) = box27686_1_gram361_run0 := by decide +kernel

private theorem box27686_1_gram361_run : box27686_1_gram357_right.bind (run row27686Orientation.signs 5 0x21303210217332102173) = box27686_1_gram361_run0 :=
  box27686_1_gram361_run0_eq

private def box27686_1_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram361_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram361_left : Option (Grid 12) := box27686_1_gram361_leftRows.map Grid.ofRows
private theorem box27686_1_gram361_left_eq : splitChild? row27686Orientation.signs box27686_1_gram361_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram361_left := by decide +kernel

private def box27686_1_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram361_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram361_right : Option (Grid 12) := box27686_1_gram361_rightRows.map Grid.ofRows
private theorem box27686_1_gram361_right_eq : splitChild? row27686Orientation.signs box27686_1_gram361_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram361_right := by decide +kernel

private def box27686_1_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram361_left.bind (run row27686Orientation.signs 8 0x21303210217332108471703121303210))).map Grid.toRows)
private def box27686_1_gram362_run0 : Option (Grid 12) := box27686_1_gram362_run0Rows.map Grid.ofRows
private theorem box27686_1_gram362_run0_eq : (box27686_1_gram361_left.bind (run row27686Orientation.signs 8 0x21303210217332108471703121303210)) = box27686_1_gram362_run0 := by decide +kernel

private theorem box27686_1_gram362_run : box27686_1_gram361_left.bind (run row27686Orientation.signs 8 0x21303210217332108471703121303210) = box27686_1_gram362_run0 :=
  box27686_1_gram362_run0_eq

private def box27686_1_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram362_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram362_left : Option (Grid 12) := box27686_1_gram362_leftRows.map Grid.ofRows
private theorem box27686_1_gram362_left_eq : splitChild? row27686Orientation.signs box27686_1_gram362_run0 0 0 1 10 (85399659460456) false = box27686_1_gram362_left := by decide +kernel

private def box27686_1_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram362_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram362_right : Option (Grid 12) := box27686_1_gram362_rightRows.map Grid.ofRows
private theorem box27686_1_gram362_right_eq : splitChild? row27686Orientation.signs box27686_1_gram362_run0 0 0 1 10 (85399659460456) true = box27686_1_gram362_right := by decide +kernel

private def box27686_1_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram362_left.bind (run row27686Orientation.signs 32 0x819791879174978387a18741973184907194917481939783917387a1809140819871973190318490917497838173807387a184a19180984084a78173807387a1a471))).map Grid.toRows)
private def box27686_1_gram363_run0 : Option (Grid 12) := box27686_1_gram363_run0Rows.map Grid.ofRows
private theorem box27686_1_gram363_run0_eq : (box27686_1_gram362_left.bind (run row27686Orientation.signs 32 0x819791879174978387a18741973184907194917481939783917387a1809140819871973190318490917497838173807387a184a19180984084a78173807387a1a471)) = box27686_1_gram363_run0 := by decide +kernel

private def box27686_1_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram363_run0.bind (run row27686Orientation.signs 1 0x8197))).map Grid.toRows)
private def box27686_1_gram363_run32 : Option (Grid 12) := box27686_1_gram363_run32Rows.map Grid.ofRows
private theorem box27686_1_gram363_run32_eq : (box27686_1_gram363_run0.bind (run row27686Orientation.signs 1 0x8197)) = box27686_1_gram363_run32 := by decide +kernel

private theorem box27686_1_gram363_run : box27686_1_gram362_left.bind (run row27686Orientation.signs 33 0x819791879174978387a18741973184907194917481939783917387a1809140819871973190318490917497838173807387a184a19180984084a78173807387a1a471) = box27686_1_gram363_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x819791879174978387a18741973184907194917481939783917387a1809140819871973190318490917497838173807387a184a19180984084a78173807387a1a471 box27686_1_gram363_run0_eq (box27686_1_gram363_run32_eq)

def box27686_1_gram363 : Tree 12 := .close 33 0x819791879174978387a18741973184907194917481939783917387a1809140819871973190318490917497838173807387a184a19180984084a78173807387a1a471
private theorem box27686_1_gram363_checked : box27686_1_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram363_run (by decide +kernel)

private def box27686_1_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram362_right.bind (run row27686Orientation.signs 27 0x91749783817387a19871973191749783817387a1984091408473817387a1403184934371984084a743a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_1_gram364_run0 : Option (Grid 12) := box27686_1_gram364_run0Rows.map Grid.ofRows
private theorem box27686_1_gram364_run0_eq : (box27686_1_gram362_right.bind (run row27686Orientation.signs 27 0x91749783817387a19871973191749783817387a1984091408473817387a1403184934371984084a743a78173807387a175a1a471a371)) = box27686_1_gram364_run0 := by decide +kernel

private theorem box27686_1_gram364_run : box27686_1_gram362_right.bind (run row27686Orientation.signs 27 0x91749783817387a19871973191749783817387a1984091408473817387a1403184934371984084a743a78173807387a175a1a471a371) = box27686_1_gram364_run0 :=
  box27686_1_gram364_run0_eq

private def box27686_1_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram364_run0 0 0 3 7 (46291544848772) false).map Grid.toRows)
private def box27686_1_gram364_left : Option (Grid 12) := box27686_1_gram364_leftRows.map Grid.ofRows
private theorem box27686_1_gram364_left_eq : splitChild? row27686Orientation.signs box27686_1_gram364_run0 0 0 3 7 (46291544848772) false = box27686_1_gram364_left := by decide +kernel

private def box27686_1_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram364_run0 0 0 3 7 (46291544848772) true).map Grid.toRows)
private def box27686_1_gram364_right : Option (Grid 12) := box27686_1_gram364_rightRows.map Grid.ofRows
private theorem box27686_1_gram364_right_eq : splitChild? row27686Orientation.signs box27686_1_gram364_run0 0 0 3 7 (46291544848772) true = box27686_1_gram364_right := by decide +kernel

private def box27686_1_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram364_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490213098103210b398917497838473527391738173217380736372703287a1809190314031213098103210917497839173817321738073703287a1a37153714371))).map Grid.toRows)
private def box27686_1_gram365_run0 : Option (Grid 12) := box27686_1_gram365_run0Rows.map Grid.ofRows
private theorem box27686_1_gram365_run0_eq : (box27686_1_gram364_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490213098103210b398917497838473527391738173217380736372703287a1809190314031213098103210917497839173817321738073703287a1a37153714371)) = box27686_1_gram365_run0 := by decide +kernel

private def box27686_1_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram365_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490))).map Grid.toRows)
private def box27686_1_gram365_run32 : Option (Grid 12) := box27686_1_gram365_run32Rows.map Grid.ofRows
private theorem box27686_1_gram365_run32_eq : (box27686_1_gram365_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490)) = box27686_1_gram365_run32 := by decide +kernel

private def box27686_1_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram365_run32.bind (run row27686Orientation.signs 14 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b781))).map Grid.toRows)
private def box27686_1_gram365_run64 : Option (Grid 12) := box27686_1_gram365_run64Rows.map Grid.ofRows
private theorem box27686_1_gram365_run64_eq : (box27686_1_gram365_run32.bind (run row27686Orientation.signs 14 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b781)) = box27686_1_gram365_run64 := by decide +kernel

private theorem box27686_1_gram365_run : box27686_1_gram364_left.bind (run row27686Orientation.signs 78 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490213098103210b398917497838473527391738173217380736372703287a1809190314031213098103210917497839173817321738073703287a1a37153714371) = box27686_1_gram365_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490213098103210b398917497838473527391738173217380736372703287a1809190314031213098103210917497839173817321738073703287a1a37153714371 box27686_1_gram365_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490 box27686_1_gram365_run32_eq (box27686_1_gram365_run64_eq))

def box27686_1_gram365 : Tree 12 := .close 78 0xb265b573b2735273b7635263b75376536352763275a1b2a1ba81b7815371874184909810321063b996b8b398b19886a5b7947194b1849174b193819397838573a2735273917321738073a6536352703287a180918471874190318490213098103210b398917497838473527391738173217380736372703287a1809190314031213098103210917497839173817321738073703287a1a37153714371
private theorem box27686_1_gram365_checked : box27686_1_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram365_run (by decide +kernel)

private def box27686_1_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram364_right.bind (run row27686Orientation.signs 32 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173807387a180918471874190318490213098103210b39891748493819397839173807387a1809190314031981091749783917381732173807387a1809143717031))).map Grid.toRows)
private def box27686_1_gram366_run0 : Option (Grid 12) := box27686_1_gram366_run0Rows.map Grid.ofRows
private theorem box27686_1_gram366_run0_eq : (box27686_1_gram364_right.bind (run row27686Orientation.signs 32 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173807387a180918471874190318490213098103210b39891748493819397839173807387a1809190314031981091749783917381732173807387a1809143717031)) = box27686_1_gram366_run0 := by decide +kernel

private def box27686_1_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram366_run0.bind (run row27686Orientation.signs 32 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173))).map Grid.toRows)
private def box27686_1_gram366_run32 : Option (Grid 12) := box27686_1_gram366_run32Rows.map Grid.ofRows
private theorem box27686_1_gram366_run32_eq : (box27686_1_gram366_run0.bind (run row27686Orientation.signs 32 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173)) = box27686_1_gram366_run32 := by decide +kernel

private def box27686_1_gram366_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram366_run32.bind (run row27686Orientation.signs 18 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974))).map Grid.toRows)
private def box27686_1_gram366_run64 : Option (Grid 12) := box27686_1_gram366_run64Rows.map Grid.ofRows
private theorem box27686_1_gram366_run64_eq : (box27686_1_gram366_run32.bind (run row27686Orientation.signs 18 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974)) = box27686_1_gram366_run64 := by decide +kernel

private theorem box27686_1_gram366_run : box27686_1_gram364_right.bind (run row27686Orientation.signs 82 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173807387a180918471874190318490213098103210b39891748493819397839173807387a1809190314031981091749783917381732173807387a1809143717031) = box27686_1_gram366_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173807387a180918471874190318490213098103210b39891748493819397839173807387a1809190314031981091749783917381732173807387a1809143717031 box27686_1_gram366_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173 box27686_1_gram366_run32_eq (box27686_1_gram366_run64_eq))

def box27686_1_gram366 : Tree 12 := .close 82 0xba53b562ba32b2a1ba81b571a371537121303210b398a398b198a387b2657194b184a974917481939783b573a27352739173217387a175a1a981b781a481a971a4718471a371537187419731849098103210b398b198b79471949174b193819397839173807387a180918471874190318490213098103210b39891748493819397839173807387a1809190314031981091749783917381732173807387a1809143717031
private theorem box27686_1_gram366_checked : box27686_1_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram366_run (by decide +kernel)

def box27686_1_gram364 : Tree 12 := .split 27 0x91749783817387a19871973191749783817387a1984091408473817387a1403184934371984084a743a78173807387a175a1a471a371 3 7 (46291544848772) box27686_1_gram365 box27686_1_gram366
private theorem box27686_1_gram364_checked : box27686_1_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram364_run box27686_1_gram364_left_eq box27686_1_gram364_right_eq box27686_1_gram365_checked box27686_1_gram366_checked

def box27686_1_gram362 : Tree 12 := .split 8 0x21303210217332108471703121303210 1 10 (85399659460456) box27686_1_gram363 box27686_1_gram364
private theorem box27686_1_gram362_checked : box27686_1_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram361_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram362_run box27686_1_gram362_left_eq box27686_1_gram362_right_eq box27686_1_gram363_checked box27686_1_gram364_checked

private def box27686_1_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram361_right.bind (run row27686Orientation.signs 12 0x321021303210817321736372537121303210217387a175a1))).map Grid.toRows)
private def box27686_1_gram367_run0 : Option (Grid 12) := box27686_1_gram367_run0Rows.map Grid.ofRows
private theorem box27686_1_gram367_run0_eq : (box27686_1_gram361_right.bind (run row27686Orientation.signs 12 0x321021303210817321736372537121303210217387a175a1)) = box27686_1_gram367_run0 := by decide +kernel

private theorem box27686_1_gram367_run : box27686_1_gram361_right.bind (run row27686Orientation.signs 12 0x321021303210817321736372537121303210217387a175a1) = box27686_1_gram367_run0 :=
  box27686_1_gram367_run0_eq

private def box27686_1_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram367_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram367_left : Option (Grid 12) := box27686_1_gram367_leftRows.map Grid.ofRows
private theorem box27686_1_gram367_left_eq : splitChild? row27686Orientation.signs box27686_1_gram367_run0 0 0 1 10 (85399659460456) false = box27686_1_gram367_left := by decide +kernel

private def box27686_1_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram367_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram367_right : Option (Grid 12) := box27686_1_gram367_rightRows.map Grid.ofRows
private theorem box27686_1_gram367_right_eq : splitChild? row27686Orientation.signs box27686_1_gram367_run0 0 0 1 10 (85399659460456) true = box27686_1_gram367_right := by decide +kernel

private def box27686_1_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram367_left.bind (run row27686Orientation.signs 24 0x876363727632768163a886a561a5a685857387a18571a62186a561a58173a653635287a185715371527375a1a371a271))).map Grid.toRows)
private def box27686_1_gram368_run0 : Option (Grid 12) := box27686_1_gram368_run0Rows.map Grid.ofRows
private theorem box27686_1_gram368_run0_eq : (box27686_1_gram367_left.bind (run row27686Orientation.signs 24 0x876363727632768163a886a561a5a685857387a18571a62186a561a58173a653635287a185715371527375a1a371a271)) = box27686_1_gram368_run0 := by decide +kernel

private theorem box27686_1_gram368_run : box27686_1_gram367_left.bind (run row27686Orientation.signs 24 0x876363727632768163a886a561a5a685857387a18571a62186a561a58173a653635287a185715371527375a1a371a271) = box27686_1_gram368_run0 :=
  box27686_1_gram368_run0_eq

def box27686_1_gram368 : Tree 12 := .close 24 0x876363727632768163a886a561a5a685857387a18571a62186a561a58173a653635287a185715371527375a1a371a271
private theorem box27686_1_gram368_checked : box27686_1_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram368_run (by decide +kernel)

private def box27686_1_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram367_right.bind (run row27686Orientation.signs 21 0x816281328261862161876175827387a1762161a58173a6537653635287a153715273817387a175a1a371))).map Grid.toRows)
private def box27686_1_gram369_run0 : Option (Grid 12) := box27686_1_gram369_run0Rows.map Grid.ofRows
private theorem box27686_1_gram369_run0_eq : (box27686_1_gram367_right.bind (run row27686Orientation.signs 21 0x816281328261862161876175827387a1762161a58173a6537653635287a153715273817387a175a1a371)) = box27686_1_gram369_run0 := by decide +kernel

private theorem box27686_1_gram369_run : box27686_1_gram367_right.bind (run row27686Orientation.signs 21 0x816281328261862161876175827387a1762161a58173a6537653635287a153715273817387a175a1a371) = box27686_1_gram369_run0 :=
  box27686_1_gram369_run0_eq

def box27686_1_gram369 : Tree 12 := .close 21 0x816281328261862161876175827387a1762161a58173a6537653635287a153715273817387a175a1a371
private theorem box27686_1_gram369_checked : box27686_1_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram369_run (by decide +kernel)

def box27686_1_gram367 : Tree 12 := .split 12 0x321021303210817321736372537121303210217387a175a1 1 10 (85399659460456) box27686_1_gram368 box27686_1_gram369
private theorem box27686_1_gram367_checked : box27686_1_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram361_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram367_run box27686_1_gram367_left_eq box27686_1_gram367_right_eq box27686_1_gram368_checked box27686_1_gram369_checked

def box27686_1_gram361 : Tree 12 := .split 5 0x21303210217332102173 1 7 (-37896595626460) box27686_1_gram362 box27686_1_gram367
private theorem box27686_1_gram361_checked : box27686_1_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram361_run box27686_1_gram361_left_eq box27686_1_gram361_right_eq box27686_1_gram362_checked box27686_1_gram367_checked

def box27686_1_gram357 : Tree 12 := .split 2 0xa273a371 3 7 (34148023756720) box27686_1_gram358 box27686_1_gram361
private theorem box27686_1_gram357_checked : box27686_1_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram357_run box27686_1_gram357_left_eq box27686_1_gram357_right_eq box27686_1_gram358_checked box27686_1_gram361_checked

def box27686_1_gram349 : Tree 12 := .split 4 0x3270703232707031 1 10 (61648127543458) box27686_1_gram350 box27686_1_gram357
theorem box27686_1_gram349_checked : box27686_1_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram349_run box27686_1_gram349_left_eq box27686_1_gram349_right_eq box27686_1_gram350_checked box27686_1_gram357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
