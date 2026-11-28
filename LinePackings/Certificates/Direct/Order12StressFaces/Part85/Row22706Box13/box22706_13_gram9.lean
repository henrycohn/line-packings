module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram8_left.bind (run row22706Orientation.signs 12 0x649060527532654032106490a05180514051853121505310))).map Grid.toRows)
private def box22706_13_gram9_run0 : Option (Grid 12) := box22706_13_gram9_run0Rows.map Grid.ofRows
private theorem box22706_13_gram9_run0_eq : (box22706_13_gram8_left.bind (run row22706Orientation.signs 12 0x649060527532654032106490a05180514051853121505310)) = box22706_13_gram9_run0 := by decide +kernel

private theorem box22706_13_gram9_run : box22706_13_gram8_left.bind (run row22706Orientation.signs 12 0x649060527532654032106490a05180514051853121505310) = box22706_13_gram9_run0 :=
  box22706_13_gram9_run0_eq

private def box22706_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram9_run0 0 0 4 5 (82589868822128) false).map Grid.toRows)
private def box22706_13_gram9_left : Option (Grid 12) := box22706_13_gram9_leftRows.map Grid.ofRows
private theorem box22706_13_gram9_left_eq : splitChild? row22706Orientation.signs box22706_13_gram9_run0 0 0 4 5 (82589868822128) false = box22706_13_gram9_left := by decide +kernel

private def box22706_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram9_run0 0 0 4 5 (82589868822128) true).map Grid.toRows)
private def box22706_13_gram9_right : Option (Grid 12) := box22706_13_gram9_rightRows.map Grid.ofRows
private theorem box22706_13_gram9_right_eq : splitChild? row22706Orientation.signs box22706_13_gram9_run0 0 0 4 5 (82589868822128) true = box22706_13_gram9_right := by decide +kernel

private def box22706_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram9_left.bind (run row22706Orientation.signs 32 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341403132a06490a9406540b296439592a390a3a253b9a29562605292a032a06490a9406540b2a692a390a3a253a051a341a940a64043757354a154a05443514051))).map Grid.toRows)
private def box22706_13_gram10_run0 : Option (Grid 12) := box22706_13_gram10_run0Rows.map Grid.ofRows
private theorem box22706_13_gram10_run0_eq : (box22706_13_gram9_left.bind (run row22706Orientation.signs 32 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341403132a06490a9406540b296439592a390a3a253b9a29562605292a032a06490a9406540b2a692a390a3a253a051a341a940a64043757354a154a05443514051)) = box22706_13_gram10_run0 := by decide +kernel

private def box22706_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram10_run0.bind (run row22706Orientation.signs 20 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341))).map Grid.toRows)
private def box22706_13_gram10_run32 : Option (Grid 12) := box22706_13_gram10_run32Rows.map Grid.ofRows
private theorem box22706_13_gram10_run32_eq : (box22706_13_gram10_run0.bind (run row22706Orientation.signs 20 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341)) = box22706_13_gram10_run32 := by decide +kernel

private theorem box22706_13_gram10_run : box22706_13_gram9_left.bind (run row22706Orientation.signs 52 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341403132a06490a9406540b296439592a390a3a253b9a29562605292a032a06490a9406540b2a692a390a3a253a051a341a940a64043757354a154a05443514051) = box22706_13_gram10_run32 :=
  run_from_eq row22706Orientation.signs 32 20 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341403132a06490a9406540b296439592a390a3a253b9a29562605292a032a06490a9406540b2a692a390a3a253a051a341a940a64043757354a154a05443514051 box22706_13_gram10_run0_eq (box22706_13_gram10_run32_eq)

def box22706_13_gram10 : Tree 12 := .close 52 0xb485847585b4b584b564845375325341b4a06490b460b0968475605490a3b083b9a2b3a26052a341403132a06490a9406540b296439592a390a3a253b9a29562605292a032a06490a9406540b2a692a390a3a253a051a341a940a64043757354a154a05443514051
private theorem box22706_13_gram10_checked : box22706_13_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram10_run (by decide +kernel)

private def box22706_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram9_right.bind (run row22706Orientation.signs 32 0xb296a94092a390a3b083a253b9a2b3a232a06490a940b296b4a592a390a3a253b9a2b5a292a032a0a940b2a692a390a3a2538053a051a341a940a640a154a05443514051))).map Grid.toRows)
private def box22706_13_gram11_run0 : Option (Grid 12) := box22706_13_gram11_run0Rows.map Grid.ofRows
private theorem box22706_13_gram11_run0_eq : (box22706_13_gram9_right.bind (run row22706Orientation.signs 32 0xb296a94092a390a3b083a253b9a2b3a232a06490a940b296b4a592a390a3a253b9a2b5a292a032a0a940b2a692a390a3a2538053a051a341a940a640a154a05443514051)) = box22706_13_gram11_run0 := by decide +kernel

private def box22706_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram11_run0.bind (run row22706Orientation.signs 2 0xb296a940))).map Grid.toRows)
private def box22706_13_gram11_run32 : Option (Grid 12) := box22706_13_gram11_run32Rows.map Grid.ofRows
private theorem box22706_13_gram11_run32_eq : (box22706_13_gram11_run0.bind (run row22706Orientation.signs 2 0xb296a940)) = box22706_13_gram11_run32 := by decide +kernel

private theorem box22706_13_gram11_run : box22706_13_gram9_right.bind (run row22706Orientation.signs 34 0xb296a94092a390a3b083a253b9a2b3a232a06490a940b296b4a592a390a3a253b9a2b5a292a032a0a940b2a692a390a3a2538053a051a341a940a640a154a05443514051) = box22706_13_gram11_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0xb296a94092a390a3b083a253b9a2b3a232a06490a940b296b4a592a390a3a253b9a2b5a292a032a0a940b2a692a390a3a2538053a051a341a940a640a154a05443514051 box22706_13_gram11_run0_eq (box22706_13_gram11_run32_eq)

private def box22706_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram11_run32 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22706_13_gram11_left : Option (Grid 12) := box22706_13_gram11_leftRows.map Grid.ofRows
private theorem box22706_13_gram11_left_eq : splitChild? row22706Orientation.signs box22706_13_gram11_run32 0 0 0 5 (184839285027344) false = box22706_13_gram11_left := by decide +kernel

private def box22706_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram11_run32 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22706_13_gram11_right : Option (Grid 12) := box22706_13_gram11_rightRows.map Grid.ofRows
private theorem box22706_13_gram11_right_eq : splitChild? row22706Orientation.signs box22706_13_gram11_run32 0 0 0 5 (184839285027344) true = box22706_13_gram11_right := by decide +kernel

private def box22706_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram11_left.bind (run row22706Orientation.signs 32 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a092a06490a94065403210b2967385847592a390a3b0838573a253b9a2b3a2b0a26052764275328271a35173514351a05140518531649042503250215065405310))).map Grid.toRows)
private def box22706_13_gram12_run0 : Option (Grid 12) := box22706_13_gram12_run0Rows.map Grid.ofRows
private theorem box22706_13_gram12_run0_eq : (box22706_13_gram11_left.bind (run row22706Orientation.signs 32 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a092a06490a94065403210b2967385847592a390a3b0838573a253b9a2b3a2b0a26052764275328271a35173514351a05140518531649042503250215065405310)) = box22706_13_gram12_run0 := by decide +kernel

private def box22706_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram12_run0.bind (run row22706Orientation.signs 32 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a0))).map Grid.toRows)
private def box22706_13_gram12_run32 : Option (Grid 12) := box22706_13_gram12_run32Rows.map Grid.ofRows
private theorem box22706_13_gram12_run32_eq : (box22706_13_gram12_run0.bind (run row22706Orientation.signs 32 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a0)) = box22706_13_gram12_run32 := by decide +kernel

private def box22706_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram12_run32.bind (run row22706Orientation.signs 12 0xb176b1a5b785617585b471a4b584b56476548453a7328532))).map Grid.toRows)
private def box22706_13_gram12_run64 : Option (Grid 12) := box22706_13_gram12_run64Rows.map Grid.ofRows
private theorem box22706_13_gram12_run64_eq : (box22706_13_gram12_run32.bind (run row22706Orientation.signs 12 0xb176b1a5b785617585b471a4b584b56476548453a7328532)) = box22706_13_gram12_run64 := by decide +kernel

private theorem box22706_13_gram12_run : box22706_13_gram11_left.bind (run row22706Orientation.signs 76 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a092a06490a94065403210b2967385847592a390a3b0838573a253b9a2b3a2b0a26052764275328271a35173514351a05140518531649042503250215065405310) = box22706_13_gram12_run64 :=
  run_from_eq row22706Orientation.signs 32 44 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a092a06490a94065403210b2967385847592a390a3b0838573a253b9a2b3a2b0a26052764275328271a35173514351a05140518531649042503250215065405310 box22706_13_gram12_run0_eq (run_from_eq row22706Orientation.signs 32 12 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a0 box22706_13_gram12_run32_eq (box22706_13_gram12_run64_eq))

def box22706_13_gram12 : Tree 12 := .close 76 0xb176b1a5b785617585b471a4b584b56476548453a7328532b781b761b4a06490b4606540762082bab296b1a561a571a470a4b584b064a854a75492a390a3b08385738453a2538253b9a2b3a26052a832a7327532a341b4a092a06490a94065403210b2967385847592a390a3b0838573a253b9a2b3a2b0a26052764275328271a35173514351a05140518531649042503250215065405310
private theorem box22706_13_gram12_checked : box22706_13_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram12_run (by decide +kernel)

private def box22706_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram11_right.bind (run row22706Orientation.signs 32 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a25360527532a34176216490a94065403210b296847571a4a75492a390a36193a2539143b9a2635261526052a7327532a35173514351a05140518531215065405310))).map Grid.toRows)
private def box22706_13_gram13_run0 : Option (Grid 12) := box22706_13_gram13_run0Rows.map Grid.ofRows
private theorem box22706_13_gram13_run0_eq : (box22706_13_gram11_right.bind (run row22706Orientation.signs 32 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a25360527532a34176216490a94065403210b296847571a4a75492a390a36193a2539143b9a2635261526052a7327532a35173514351a05140518531215065405310)) = box22706_13_gram13_run0 := by decide +kernel

private def box22706_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram13_run0.bind (run row22706Orientation.signs 30 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a253))).map Grid.toRows)
private def box22706_13_gram13_run32 : Option (Grid 12) := box22706_13_gram13_run32Rows.map Grid.ofRows
private theorem box22706_13_gram13_run32_eq : (box22706_13_gram13_run0.bind (run row22706Orientation.signs 30 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a253)) = box22706_13_gram13_run32 := by decide +kernel

private theorem box22706_13_gram13_run : box22706_13_gram11_right.bind (run row22706Orientation.signs 62 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a25360527532a34176216490a94065403210b296847571a4a75492a390a36193a2539143b9a2635261526052a7327532a35173514351a05140518531215065405310) = box22706_13_gram13_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a25360527532a34176216490a94065403210b296847571a4a75492a390a36193a2539143b9a2635261526052a7327532a35173514351a05140518531215065405310 box22706_13_gram13_run0_eq (box22706_13_gram13_run32_eq)

private def box22706_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram13_run32 0 0 4 5 (87680479490134) false).map Grid.toRows)
private def box22706_13_gram13_left : Option (Grid 12) := box22706_13_gram13_leftRows.map Grid.ofRows
private theorem box22706_13_gram13_left_eq : splitChild? row22706Orientation.signs box22706_13_gram13_run32 0 0 4 5 (87680479490134) false = box22706_13_gram13_left := by decide +kernel

private def box22706_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram13_run32 0 0 4 5 (87680479490134) true).map Grid.toRows)
private def box22706_13_gram13_right : Option (Grid 12) := box22706_13_gram13_rightRows.map Grid.ofRows
private theorem box22706_13_gram13_right_eq : splitChild? row22706Orientation.signs box22706_13_gram13_run32 0 0 4 5 (87680479490134) true = box22706_13_gram13_right := by decide +kernel

private def box22706_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram13_left.bind (run row22706Orientation.signs 32 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051a34132a06490a940b1a54395617571a4b584b5648564a7547654a3547354a1549154a054619384539143b1a26352605286b176b1b78143514051b4a064906540))).map Grid.toRows)
private def box22706_13_gram14_run0 : Option (Grid 12) := box22706_13_gram14_run0Rows.map Grid.ofRows
private theorem box22706_13_gram14_run0_eq : (box22706_13_gram13_left.bind (run row22706Orientation.signs 32 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051a34132a06490a940b1a54395617571a4b584b5648564a7547654a3547354a1549154a054619384539143b1a26352605286b176b1b78143514051b4a064906540)) = box22706_13_gram14_run0 := by decide +kernel

private def box22706_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram14_run0.bind (run row22706Orientation.signs 32 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051))).map Grid.toRows)
private def box22706_13_gram14_run32 : Option (Grid 12) := box22706_13_gram14_run32Rows.map Grid.ofRows
private theorem box22706_13_gram14_run32_eq : (box22706_13_gram14_run0.bind (run row22706Orientation.signs 32 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051)) = box22706_13_gram14_run32 := by decide +kernel

private def box22706_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram14_run32.bind (run row22706Orientation.signs 9 0x8475846586b485b4b5846574b56475647654))).map Grid.toRows)
private def box22706_13_gram14_run64 : Option (Grid 12) := box22706_13_gram14_run64Rows.map Grid.ofRows
private theorem box22706_13_gram14_run64_eq : (box22706_13_gram14_run32.bind (run row22706Orientation.signs 9 0x8475846586b485b4b5846574b56475647654)) = box22706_13_gram14_run64 := by decide +kernel

private theorem box22706_13_gram14_run : box22706_13_gram13_left.bind (run row22706Orientation.signs 73 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051a34132a06490a940b1a54395617571a4b584b5648564a7547654a3547354a1549154a054619384539143b1a26352605286b176b1b78143514051b4a064906540) = box22706_13_gram14_run64 :=
  run_from_eq row22706Orientation.signs 32 41 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051a34132a06490a940b1a54395617571a4b584b5648564a7547654a3547354a1549154a054619384539143b1a26352605286b176b1b78143514051b4a064906540 box22706_13_gram14_run0_eq (run_from_eq row22706Orientation.signs 32 9 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051 box22706_13_gram14_run32_eq (box22706_13_gram14_run64_eq))

def box22706_13_gram14 : Tree 12 := .close 73 0x8475846586b485b4b5846574b56475647654753276b1b7818461b4a032a0b4906490b96073b8b18764858475617571a48564765490a36193b08384539143b3a2b1a2b0a2a732753286b176b1b781b761a051a34132a06490a940b1a54395617571a4b584b5648564a7547654a3547354a1549154a054619384539143b1a26352605286b176b1b78143514051b4a064906540
private theorem box22706_13_gram14_checked : box22706_13_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram14_run (by decide +kernel)

private def box22706_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram13_right.bind (run row22706Orientation.signs 32 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b186718271b761a051a341a6b0b4a032a06490a940a6406540a83061a571a48064a7547654a3547354a154a0548453b1a2b0a2605286b1435140516490a6406540))).map Grid.toRows)
private def box22706_13_gram15_run0 : Option (Grid 12) := box22706_13_gram15_run0Rows.map Grid.ofRows
private theorem box22706_13_gram15_run0_eq : (box22706_13_gram13_right.bind (run row22706Orientation.signs 32 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b186718271b761a051a341a6b0b4a032a06490a940a6406540a83061a571a48064a7547654a3547354a154a0548453b1a2b0a2605286b1435140516490a6406540)) = box22706_13_gram15_run0 := by decide +kernel

private def box22706_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram15_run0.bind (run row22706Orientation.signs 32 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b1))).map Grid.toRows)
private def box22706_13_gram15_run32 : Option (Grid 12) := box22706_13_gram15_run32Rows.map Grid.ofRows
private theorem box22706_13_gram15_run32_eq : (box22706_13_gram15_run0.bind (run row22706Orientation.signs 32 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b1)) = box22706_13_gram15_run32 := by decide +kernel

private def box22706_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram15_run32.bind (run row22706Orientation.signs 4 0xb476b78564858475))).map Grid.toRows)
private def box22706_13_gram15_run64 : Option (Grid 12) := box22706_13_gram15_run64Rows.map Grid.ofRows
private theorem box22706_13_gram15_run64_eq : (box22706_13_gram15_run32.bind (run row22706Orientation.signs 4 0xb476b78564858475)) = box22706_13_gram15_run64 := by decide +kernel

private theorem box22706_13_gram15_run : box22706_13_gram13_right.bind (run row22706Orientation.signs 68 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b186718271b761a051a341a6b0b4a032a06490a940a6406540a83061a571a48064a7547654a3547354a154a0548453b1a2b0a2605286b1435140516490a6406540) = box22706_13_gram15_run64 :=
  run_from_eq row22706Orientation.signs 32 36 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b186718271b761a051a341a6b0b4a032a06490a940a6406540a83061a571a48064a7547654a3547354a154a0548453b1a2b0a2605286b1435140516490a6406540 box22706_13_gram15_run0_eq (run_from_eq row22706Orientation.signs 32 4 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b1 box22706_13_gram15_run32_eq (box22706_13_gram15_run64_eq))

def box22706_13_gram15 : Tree 12 := .close 68 0xb476b7856485847585b4b584b564765484538532753286b176b1b781b4a032a06490b46082bab187a8b6b29661a58475b064735492a390a3b083a253b9a2b3a2b1a26052753286b186718271b761a051a341a6b0b4a032a06490a940a6406540a83061a571a48064a7547654a3547354a154a0548453b1a2b0a2605286b1435140516490a6406540
private theorem box22706_13_gram15_checked : box22706_13_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram15_run (by decide +kernel)

def box22706_13_gram13 : Tree 12 := .split 62 0x605264906540b29661a5915492a390a3b083b9a2b5a2b3a2b1a2b0a2956260526490a940a640b29692a390a3b9a2a9406540b296b9a292a390a3a25360527532a34176216490a94065403210b296847571a4a75492a390a36193a2539143b9a2635261526052a7327532a35173514351a05140518531215065405310 4 5 (87680479490134) box22706_13_gram14 box22706_13_gram15
private theorem box22706_13_gram13_checked : box22706_13_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram13_run box22706_13_gram13_left_eq box22706_13_gram13_right_eq box22706_13_gram14_checked box22706_13_gram15_checked

def box22706_13_gram11 : Tree 12 := .split 34 0xb296a94092a390a3b083a253b9a2b3a232a06490a940b296b4a592a390a3a253b9a2b5a292a032a0a940b2a692a390a3a2538053a051a341a940a640a154a05443514051 0 5 (184839285027344) box22706_13_gram12 box22706_13_gram13
private theorem box22706_13_gram11_checked : box22706_13_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram11_run box22706_13_gram11_left_eq box22706_13_gram11_right_eq box22706_13_gram12_checked box22706_13_gram13_checked

def box22706_13_gram9 : Tree 12 := .split 12 0x649060527532654032106490a05180514051853121505310 4 5 (82589868822128) box22706_13_gram10 box22706_13_gram11
theorem box22706_13_gram9_checked : box22706_13_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram9_run box22706_13_gram9_left_eq box22706_13_gram9_right_eq box22706_13_gram10_checked box22706_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
