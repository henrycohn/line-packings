module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_14_gram7_run : box23830_14_gram6_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram6_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram6_left

private def box23830_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram6_left 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23830_14_gram7_left : Option (Grid 12) := box23830_14_gram7_leftRows.map Grid.ofRows
private theorem box23830_14_gram7_left_eq : splitChild? row23830Orientation.signs box23830_14_gram6_left 0 0 0 5 (177104068401801) false = box23830_14_gram7_left := by decide +kernel

private def box23830_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram6_left 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23830_14_gram7_right : Option (Grid 12) := box23830_14_gram7_rightRows.map Grid.ofRows
private theorem box23830_14_gram7_right_eq : splitChild? row23830Orientation.signs box23830_14_gram6_left 0 0 0 5 (177104068401801) true = box23830_14_gram7_right := by decide +kernel

private def box23830_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram7_left.bind (run row23830Orientation.signs 14 0x21303210738575327032213032107385213032102130321021505310))).map Grid.toRows)
private def box23830_14_gram8_run0 : Option (Grid 12) := box23830_14_gram8_run0Rows.map Grid.ofRows
private theorem box23830_14_gram8_run0_eq : (box23830_14_gram7_left.bind (run row23830Orientation.signs 14 0x21303210738575327032213032107385213032102130321021505310)) = box23830_14_gram8_run0 := by decide +kernel

private theorem box23830_14_gram8_run : box23830_14_gram7_left.bind (run row23830Orientation.signs 14 0x21303210738575327032213032107385213032102130321021505310) = box23830_14_gram8_run0 :=
  box23830_14_gram8_run0_eq

private def box23830_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram8_run0 0 0 1 11 (81973658304862) false).map Grid.toRows)
private def box23830_14_gram8_left : Option (Grid 12) := box23830_14_gram8_leftRows.map Grid.ofRows
private theorem box23830_14_gram8_left_eq : splitChild? row23830Orientation.signs box23830_14_gram8_run0 0 0 1 11 (81973658304862) false = box23830_14_gram8_left := by decide +kernel

private def box23830_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram8_run0 0 0 1 11 (81973658304862) true).map Grid.toRows)
private def box23830_14_gram8_right : Option (Grid 12) := box23830_14_gram8_rightRows.map Grid.ofRows
private theorem box23830_14_gram8_right_eq : splitChild? row23830Orientation.signs box23830_14_gram8_run0 0 0 1 11 (81973658304862) true = box23830_14_gram8_right := by decide +kernel

private def box23830_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram8_left.bind (run row23830Orientation.signs 25 0x64b0b69064909043432194b0742042539043432194b042539043432194b042539043432194b0425340514321425354b1b051))).map Grid.toRows)
private def box23830_14_gram9_run0 : Option (Grid 12) := box23830_14_gram9_run0Rows.map Grid.ofRows
private theorem box23830_14_gram9_run0_eq : (box23830_14_gram8_left.bind (run row23830Orientation.signs 25 0x64b0b69064909043432194b0742042539043432194b042539043432194b042539043432194b0425340514321425354b1b051)) = box23830_14_gram9_run0 := by decide +kernel

private theorem box23830_14_gram9_run : box23830_14_gram8_left.bind (run row23830Orientation.signs 25 0x64b0b69064909043432194b0742042539043432194b042539043432194b042539043432194b0425340514321425354b1b051) = box23830_14_gram9_run0 :=
  box23830_14_gram9_run0_eq

private def box23830_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram9_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box23830_14_gram9_left : Option (Grid 12) := box23830_14_gram9_leftRows.map Grid.ofRows
private theorem box23830_14_gram9_left_eq : splitChild? row23830Orientation.signs box23830_14_gram9_run0 0 0 0 5 (171733176178350) false = box23830_14_gram9_left := by decide +kernel

private def box23830_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram9_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box23830_14_gram9_right : Option (Grid 12) := box23830_14_gram9_rightRows.map Grid.ofRows
private theorem box23830_14_gram9_right_eq : splitChild? row23830Orientation.signs box23830_14_gram9_run0 0 0 0 5 (171733176178350) true = box23830_14_gram9_right := by decide +kernel

private def box23830_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram9_left.bind (run row23830Orientation.signs 32 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b0514051732153214321502194b064b0b690649021307420532071203210738576a47053904365b261b28642753274324351b2514251b05140514321735021505310))).map Grid.toRows)
private def box23830_14_gram10_run0 : Option (Grid 12) := box23830_14_gram10_run0Rows.map Grid.ofRows
private theorem box23830_14_gram10_run0_eq : (box23830_14_gram9_left.bind (run row23830Orientation.signs 32 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b0514051732153214321502194b064b0b690649021307420532071203210738576a47053904365b261b28642753274324351b2514251b05140514321735021505310)) = box23830_14_gram10_run0 := by decide +kernel

private def box23830_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram10_run0.bind (run row23830Orientation.signs 32 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b051))).map Grid.toRows)
private def box23830_14_gram10_run32 : Option (Grid 12) := box23830_14_gram10_run32Rows.map Grid.ofRows
private theorem box23830_14_gram10_run32_eq : (box23830_14_gram10_run0.bind (run row23830Orientation.signs 32 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b051)) = box23830_14_gram10_run32 := by decide +kernel

private def box23830_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram10_run32.bind (run row23830Orientation.signs 16 0x867576a465b265727532743286b176b185b1b7814351b2514251325173215321))).map Grid.toRows)
private def box23830_14_gram10_run64 : Option (Grid 12) := box23830_14_gram10_run64Rows.map Grid.ofRows
private theorem box23830_14_gram10_run64_eq : (box23830_14_gram10_run32.bind (run row23830Orientation.signs 16 0x867576a465b265727532743286b176b185b1b7814351b2514251325173215321)) = box23830_14_gram10_run64 := by decide +kernel

private theorem box23830_14_gram10_run : box23830_14_gram9_left.bind (run row23830Orientation.signs 80 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b0514051732153214321502194b064b0b690649021307420532071203210738576a47053904365b261b28642753274324351b2514251b05140514321735021505310) = box23830_14_gram10_run64 :=
  run_from_eq row23830Orientation.signs 32 48 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b0514051732153214321502194b064b0b690649021307420532071203210738576a47053904365b261b28642753274324351b2514251b05140514321735021505310 box23830_14_gram10_run0_eq (run_from_eq row23830Orientation.signs 32 16 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b051 box23830_14_gram10_run32_eq (box23830_14_gram10_run64_eq))

def box23830_14_gram10 : Tree 12 := .close 80 0x867576a465b265727532743286b176b185b1b7814351b251425132517321532164b0b6902150b64021307420532071204210321064a774a6738576a486534253815321539043637261726072765263527052753274327132435142513251b0514051732153214321502194b064b0b690649021307420532071203210738576a47053904365b261b28642753274324351b2514251b05140514321735021505310
private theorem box23830_14_gram10_checked : box23830_14_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram10_run (by decide +kernel)

private def box23830_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram9_right.bind (run row23830Orientation.signs 32 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b69064902130742071203210738576a442539043705275327432b781432194b064b0b6906490213074207120321086b942539043713243514251b0514051432121505310))).map Grid.toRows)
private def box23830_14_gram11_run0 : Option (Grid 12) := box23830_14_gram11_run0Rows.map Grid.ofRows
private theorem box23830_14_gram11_run0_eq : (box23830_14_gram9_right.bind (run row23830Orientation.signs 32 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b69064902130742071203210738576a442539043705275327432b781432194b064b0b6906490213074207120321086b942539043713243514251b0514051432121505310)) = box23830_14_gram11_run0 := by decide +kernel

private def box23830_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram11_run0.bind (run row23830Orientation.signs 30 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b6906490))).map Grid.toRows)
private def box23830_14_gram11_run32 : Option (Grid 12) := box23830_14_gram11_run32Rows.map Grid.ofRows
private theorem box23830_14_gram11_run32_eq : (box23830_14_gram11_run0.bind (run row23830Orientation.signs 30 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b6906490)) = box23830_14_gram11_run32 := by decide +kernel

private theorem box23830_14_gram11_run : box23830_14_gram9_right.bind (run row23830Orientation.signs 62 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b69064902130742071203210738576a442539043705275327432b781432194b064b0b6906490213074207120321086b942539043713243514251b0514051432121505310) = box23830_14_gram11_run32 :=
  run_from_eq row23830Orientation.signs 32 30 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b69064902130742071203210738576a442539043705275327432b781432194b064b0b6906490213074207120321086b942539043713243514251b0514051432121505310 box23830_14_gram11_run0_eq (box23830_14_gram11_run32_eq)

def box23830_14_gram11 : Tree 12 := .close 62 0x8176867576a465b2657261727532713286b176b1b251732164b061b0b69064a774a6738576a490436172607275327432432176b094b064b0b69064902130742071203210738576a442539043705275327432b781432194b064b0b6906490213074207120321086b942539043713243514251b0514051432121505310
private theorem box23830_14_gram11_checked : box23830_14_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram11_run (by decide +kernel)

def box23830_14_gram9 : Tree 12 := .split 25 0x64b0b69064909043432194b0742042539043432194b042539043432194b042539043432194b0425340514321425354b1b051 0 5 (171733176178350) box23830_14_gram10 box23830_14_gram11
private theorem box23830_14_gram9_checked : box23830_14_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram9_run box23830_14_gram9_left_eq box23830_14_gram9_right_eq box23830_14_gram10_checked box23830_14_gram11_checked

private def box23830_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram8_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram12_run0 : Option (Grid 12) := box23830_14_gram12_run0Rows.map Grid.ofRows
private theorem box23830_14_gram12_run0_eq : (box23830_14_gram8_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram12_run0 := by decide +kernel

private theorem box23830_14_gram12_run : box23830_14_gram8_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram12_run0 :=
  box23830_14_gram12_run0_eq

private def box23830_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram12_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box23830_14_gram12_left : Option (Grid 12) := box23830_14_gram12_leftRows.map Grid.ofRows
private theorem box23830_14_gram12_left_eq : splitChild? row23830Orientation.signs box23830_14_gram12_run0 0 0 0 5 (171733176178350) false = box23830_14_gram12_left := by decide +kernel

private def box23830_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram12_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box23830_14_gram12_right : Option (Grid 12) := box23830_14_gram12_rightRows.map Grid.ofRows
private theorem box23830_14_gram12_right_eq : splitChild? row23830Orientation.signs box23830_14_gram12_run0 0 0 0 5 (171733176178350) true = box23830_14_gram12_right := by decide +kernel

private def box23830_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram12_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150))).map Grid.toRows)
private def box23830_14_gram13_run0 : Option (Grid 12) := box23830_14_gram13_run0Rows.map Grid.ofRows
private theorem box23830_14_gram13_run0_eq : (box23830_14_gram12_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150)) = box23830_14_gram13_run0 := by decide +kernel

private theorem box23830_14_gram13_run : box23830_14_gram12_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150) = box23830_14_gram13_run0 :=
  box23830_14_gram13_run0_eq

def box23830_14_gram13 : Tree 12 := .close 9 0x325121305320325153203210213032102150
private theorem box23830_14_gram13_checked : box23830_14_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram13_run (by decide +kernel)

private def box23830_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram12_right.bind (run row23830Orientation.signs 32 0x213071203210825390437052753281327132b78182717321432194b021307120321073857532813271324251b721213071203210738586938253904363b27532432194b0b6902130321098b3b3514351b2514251b051405121505310))).map Grid.toRows)
private def box23830_14_gram14_run0 : Option (Grid 12) := box23830_14_gram14_run0Rows.map Grid.ofRows
private theorem box23830_14_gram14_run0_eq : (box23830_14_gram12_right.bind (run row23830Orientation.signs 32 0x213071203210825390437052753281327132b78182717321432194b021307120321073857532813271324251b721213071203210738586938253904363b27532432194b0b6902130321098b3b3514351b2514251b051405121505310)) = box23830_14_gram14_run0 := by decide +kernel

private def box23830_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram14_run0.bind (run row23830Orientation.signs 14 0x213071203210825390437052753281327132b78182717321432194b0))).map Grid.toRows)
private def box23830_14_gram14_run32 : Option (Grid 12) := box23830_14_gram14_run32Rows.map Grid.ofRows
private theorem box23830_14_gram14_run32_eq : (box23830_14_gram14_run0.bind (run row23830Orientation.signs 14 0x213071203210825390437052753281327132b78182717321432194b0)) = box23830_14_gram14_run32 := by decide +kernel

private theorem box23830_14_gram14_run : box23830_14_gram12_right.bind (run row23830Orientation.signs 46 0x213071203210825390437052753281327132b78182717321432194b021307120321073857532813271324251b721213071203210738586938253904363b27532432194b0b6902130321098b3b3514351b2514251b051405121505310) = box23830_14_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0x213071203210825390437052753281327132b78182717321432194b021307120321073857532813271324251b721213071203210738586938253904363b27532432194b0b6902130321098b3b3514351b2514251b051405121505310 box23830_14_gram14_run0_eq (box23830_14_gram14_run32_eq)

private def box23830_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram14_run32 0 0 1 11 (87293187909477) false).map Grid.toRows)
private def box23830_14_gram14_left : Option (Grid 12) := box23830_14_gram14_leftRows.map Grid.ofRows
private theorem box23830_14_gram14_left_eq : splitChild? row23830Orientation.signs box23830_14_gram14_run32 0 0 1 11 (87293187909477) false = box23830_14_gram14_left := by decide +kernel

private def box23830_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram14_run32 0 0 1 11 (87293187909477) true).map Grid.toRows)
private def box23830_14_gram14_right : Option (Grid 12) := box23830_14_gram14_rightRows.map Grid.ofRows
private theorem box23830_14_gram14_right_eq : splitChild? row23830Orientation.signs box23830_14_gram14_run32 0 0 1 11 (87293187909477) true = box23830_14_gram14_right := by decide +kernel

private def box23830_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram14_left.bind (run row23830Orientation.signs 30 0x76a476b064b0b69064a774a676a490436072743276b094b064b0b690742076a4904343514251405194b064b0b6907420743254b142b1b781b251b051))).map Grid.toRows)
private def box23830_14_gram15_run0 : Option (Grid 12) := box23830_14_gram15_run0Rows.map Grid.ofRows
private theorem box23830_14_gram15_run0_eq : (box23830_14_gram14_left.bind (run row23830Orientation.signs 30 0x76a476b064b0b69064a774a676a490436072743276b094b064b0b690742076a4904343514251405194b064b0b6907420743254b142b1b781b251b051)) = box23830_14_gram15_run0 := by decide +kernel

private theorem box23830_14_gram15_run : box23830_14_gram14_left.bind (run row23830Orientation.signs 30 0x76a476b064b0b69064a774a676a490436072743276b094b064b0b690742076a4904343514251405194b064b0b6907420743254b142b1b781b251b051) = box23830_14_gram15_run0 :=
  box23830_14_gram15_run0_eq

def box23830_14_gram15 : Tree 12 := .close 30 0x76a476b064b0b69064a774a676a490436072743276b094b064b0b690742076a4904343514251405194b064b0b6907420743254b142b1b781b251b051
private theorem box23830_14_gram15_checked : box23830_14_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram15_run (by decide +kernel)

private def box23830_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram14_right.bind (run row23830Orientation.signs 32 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1432194b064b0b6907420738576a4a19482534253904365b27432813285b182b143514251405194b064b0b69074204253813254b182b18691b251b05191b061b0))).map Grid.toRows)
private def box23830_14_gram16_run0 : Option (Grid 12) := box23830_14_gram16_run0Rows.map Grid.ofRows
private theorem box23830_14_gram16_run0_eq : (box23830_14_gram14_right.bind (run row23830Orientation.signs 32 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1432194b064b0b6907420738576a4a19482534253904365b27432813285b182b143514251405194b064b0b69074204253813254b182b18691b251b05191b061b0)) = box23830_14_gram16_run0 := by decide +kernel

private def box23830_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram16_run0.bind (run row23830Orientation.signs 30 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1))).map Grid.toRows)
private def box23830_14_gram16_run32 : Option (Grid 12) := box23830_14_gram16_run32Rows.map Grid.ofRows
private theorem box23830_14_gram16_run32_eq : (box23830_14_gram16_run0.bind (run row23830Orientation.signs 30 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1)) = box23830_14_gram16_run32 := by decide +kernel

private theorem box23830_14_gram16_run : box23830_14_gram14_right.bind (run row23830Orientation.signs 62 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1432194b064b0b6907420738576a4a19482534253904365b27432813285b182b143514251405194b064b0b69074204253813254b182b18691b251b05191b061b0) = box23830_14_gram16_run32 :=
  run_from_eq row23830Orientation.signs 32 30 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1432194b064b0b6907420738576a4a19482534253904365b27432813285b182b143514251405194b064b0b69074204253813254b182b18691b251b05191b061b0 box23830_14_gram16_run0_eq (box23830_14_gram16_run32_eq)

def box23830_14_gram16 : Tree 12 := .close 62 0x61a7618781b671b6b786867576a4a16465b261b265726172753286b185b176b064b0b69064a774a6738576a4904361726072765275327432813285b1432194b064b0b6907420738576a4a19482534253904365b27432813285b182b143514251405194b064b0b69074204253813254b182b18691b251b05191b061b0
private theorem box23830_14_gram16_checked : box23830_14_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram16_run (by decide +kernel)

def box23830_14_gram14 : Tree 12 := .split 46 0x213071203210825390437052753281327132b78182717321432194b021307120321073857532813271324251b721213071203210738586938253904363b27532432194b0b6902130321098b3b3514351b2514251b051405121505310 1 11 (87293187909477) box23830_14_gram15 box23830_14_gram16
private theorem box23830_14_gram14_checked : box23830_14_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram14_run box23830_14_gram14_left_eq box23830_14_gram14_right_eq box23830_14_gram15_checked box23830_14_gram16_checked

def box23830_14_gram12 : Tree 12 := .split 1 0x54b1 0 5 (171733176178350) box23830_14_gram13 box23830_14_gram14
private theorem box23830_14_gram12_checked : box23830_14_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram12_run box23830_14_gram12_left_eq box23830_14_gram12_right_eq box23830_14_gram13_checked box23830_14_gram14_checked

def box23830_14_gram8 : Tree 12 := .split 14 0x21303210738575327032213032107385213032102130321021505310 1 11 (81973658304862) box23830_14_gram9 box23830_14_gram12
private theorem box23830_14_gram8_checked : box23830_14_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram8_run box23830_14_gram8_left_eq box23830_14_gram8_right_eq box23830_14_gram9_checked box23830_14_gram12_checked

private def box23830_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram7_right.bind (run row23830Orientation.signs 3 0xb720b0515310))).map Grid.toRows)
private def box23830_14_gram17_run0 : Option (Grid 12) := box23830_14_gram17_run0Rows.map Grid.ofRows
private theorem box23830_14_gram17_run0_eq : (box23830_14_gram7_right.bind (run row23830Orientation.signs 3 0xb720b0515310)) = box23830_14_gram17_run0 := by decide +kernel

private theorem box23830_14_gram17_run : box23830_14_gram7_right.bind (run row23830Orientation.signs 3 0xb720b0515310) = box23830_14_gram17_run0 :=
  box23830_14_gram17_run0_eq

private def box23830_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram17_run0 0 0 1 11 (81973658304862) false).map Grid.toRows)
private def box23830_14_gram17_left : Option (Grid 12) := box23830_14_gram17_leftRows.map Grid.ofRows
private theorem box23830_14_gram17_left_eq : splitChild? row23830Orientation.signs box23830_14_gram17_run0 0 0 1 11 (81973658304862) false = box23830_14_gram17_left := by decide +kernel

private def box23830_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram17_run0 0 0 1 11 (81973658304862) true).map Grid.toRows)
private def box23830_14_gram17_right : Option (Grid 12) := box23830_14_gram17_rightRows.map Grid.ofRows
private theorem box23830_14_gram17_right_eq : splitChild? row23830Orientation.signs box23830_14_gram17_run0 0 0 1 11 (81973658304862) true = box23830_14_gram17_right := by decide +kernel

private def box23830_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram17_left.bind (run row23830Orientation.signs 21 0x94b032407385425390437532703294b0324073854253904394b03240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_14_gram18_run0 : Option (Grid 12) := box23830_14_gram18_run0Rows.map Grid.ofRows
private theorem box23830_14_gram18_run0_eq : (box23830_14_gram17_left.bind (run row23830Orientation.signs 21 0x94b032407385425390437532703294b0324073854253904394b03240425390434351405194b054b1b051)) = box23830_14_gram18_run0 := by decide +kernel

private theorem box23830_14_gram18_run : box23830_14_gram17_left.bind (run row23830Orientation.signs 21 0x94b032407385425390437532703294b0324073854253904394b03240425390434351405194b054b1b051) = box23830_14_gram18_run0 :=
  box23830_14_gram18_run0_eq

private def box23830_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram18_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram18_left : Option (Grid 12) := box23830_14_gram18_leftRows.map Grid.ofRows
private theorem box23830_14_gram18_left_eq : splitChild? row23830Orientation.signs box23830_14_gram18_run0 0 0 0 5 (182474960625252) false = box23830_14_gram18_left := by decide +kernel

private def box23830_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram18_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram18_right : Option (Grid 12) := box23830_14_gram18_rightRows.map Grid.ofRows
private theorem box23830_14_gram18_right_eq : splitChild? row23830Orientation.signs box23830_14_gram18_run0 0 0 0 5 (182474960625252) true = box23830_14_gram18_right := by decide +kernel

private def box23830_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram18_left.bind (run row23830Orientation.signs 32 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310))).map Grid.toRows)
private def box23830_14_gram19_run0 : Option (Grid 12) := box23830_14_gram19_run0Rows.map Grid.ofRows
private theorem box23830_14_gram19_run0_eq : (box23830_14_gram18_left.bind (run row23830Orientation.signs 32 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310)) = box23830_14_gram19_run0 := by decide +kernel

private def box23830_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram19_run0.bind (run row23830Orientation.signs 29 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432))).map Grid.toRows)
private def box23830_14_gram19_run32 : Option (Grid 12) := box23830_14_gram19_run32Rows.map Grid.ofRows
private theorem box23830_14_gram19_run32_eq : (box23830_14_gram19_run0.bind (run row23830Orientation.signs 29 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432)) = box23830_14_gram19_run32 := by decide +kernel

private theorem box23830_14_gram19_run : box23830_14_gram18_left.bind (run row23830Orientation.signs 61 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310) = box23830_14_gram19_run32 :=
  run_from_eq row23830Orientation.signs 32 29 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310 box23830_14_gram19_run0_eq (box23830_14_gram19_run32_eq)

def box23830_14_gram19 : Tree 12 := .close 61 0x90646072704276b1b78164b0b69064a771b674a676a461726072b76276b1b78194b064b0b690742064a776a49043617260727052764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310
private theorem box23830_14_gram19_checked : box23830_14_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram19_run (by decide +kernel)

private def box23830_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram18_right.bind (run row23830Orientation.signs 32 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b7627052764275327432713294b064b0b6906490742076a442539043743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310))).map Grid.toRows)
private def box23830_14_gram20_run0 : Option (Grid 12) := box23830_14_gram20_run0Rows.map Grid.ofRows
private theorem box23830_14_gram20_run0_eq : (box23830_14_gram18_right.bind (run row23830Orientation.signs 32 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b7627052764275327432713294b064b0b6906490742076a442539043743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310)) = box23830_14_gram20_run0 := by decide +kernel

private def box23830_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram20_run0.bind (run row23830Orientation.signs 24 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b762))).map Grid.toRows)
private def box23830_14_gram20_run32 : Option (Grid 12) := box23830_14_gram20_run32Rows.map Grid.ofRows
private theorem box23830_14_gram20_run32_eq : (box23830_14_gram20_run0.bind (run row23830Orientation.signs 24 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b762)) = box23830_14_gram20_run32 := by decide +kernel

private theorem box23830_14_gram20_run : box23830_14_gram18_right.bind (run row23830Orientation.signs 56 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b7627052764275327432713294b064b0b6906490742076a442539043743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310) = box23830_14_gram20_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b7627052764275327432713294b064b0b6906490742076a442539043743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310 box23830_14_gram20_run0_eq (box23830_14_gram20_run32_eq)

def box23830_14_gram20 : Tree 12 := .close 56 0x906490436072704276b1b78164a771b674a676a46172b76276b194b064b0b690742064a774a676a4904361726072b7627052764275327432713294b064b0b6906490742076a442539043743294b064b0b6906490324074207120738542539043705275324351b251b051405121505310
private theorem box23830_14_gram20_checked : box23830_14_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram20_run (by decide +kernel)

def box23830_14_gram18 : Tree 12 := .split 21 0x94b032407385425390437532703294b0324073854253904394b03240425390434351405194b054b1b051 0 5 (182474960625252) box23830_14_gram19 box23830_14_gram20
private theorem box23830_14_gram18_checked : box23830_14_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram18_run box23830_14_gram18_left_eq box23830_14_gram18_right_eq box23830_14_gram19_checked box23830_14_gram20_checked

private def box23830_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram17_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram21_run0 : Option (Grid 12) := box23830_14_gram21_run0Rows.map Grid.ofRows
private theorem box23830_14_gram21_run0_eq : (box23830_14_gram17_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram21_run0 := by decide +kernel

private theorem box23830_14_gram21_run : box23830_14_gram17_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram21_run0 :=
  box23830_14_gram21_run0_eq

private def box23830_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram21_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram21_left : Option (Grid 12) := box23830_14_gram21_leftRows.map Grid.ofRows
private theorem box23830_14_gram21_left_eq : splitChild? row23830Orientation.signs box23830_14_gram21_run0 0 0 0 5 (182474960625252) false = box23830_14_gram21_left := by decide +kernel

private def box23830_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram21_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram21_right : Option (Grid 12) := box23830_14_gram21_rightRows.map Grid.ofRows
private theorem box23830_14_gram21_right_eq : splitChild? row23830Orientation.signs box23830_14_gram21_run0 0 0 0 5 (182474960625252) true = box23830_14_gram21_right := by decide +kernel

private def box23830_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram21_left.bind (run row23830Orientation.signs 20 0x904370527532713294b086b99043703294b0b69071203210738570324351b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram22_run0 : Option (Grid 12) := box23830_14_gram22_run0Rows.map Grid.ofRows
private theorem box23830_14_gram22_run0_eq : (box23830_14_gram21_left.bind (run row23830Orientation.signs 20 0x904370527532713294b086b99043703294b0b69071203210738570324351b0514051325021505310)) = box23830_14_gram22_run0 := by decide +kernel

private theorem box23830_14_gram22_run : box23830_14_gram21_left.bind (run row23830Orientation.signs 20 0x904370527532713294b086b99043703294b0b69071203210738570324351b0514051325021505310) = box23830_14_gram22_run0 :=
  box23830_14_gram22_run0_eq

private def box23830_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram22_run0 0 0 1 11 (87293187909477) false).map Grid.toRows)
private def box23830_14_gram22_left : Option (Grid 12) := box23830_14_gram22_leftRows.map Grid.ofRows
private theorem box23830_14_gram22_left_eq : splitChild? row23830Orientation.signs box23830_14_gram22_run0 0 0 1 11 (87293187909477) false = box23830_14_gram22_left := by decide +kernel

private def box23830_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram22_run0 0 0 1 11 (87293187909477) true).map Grid.toRows)
private def box23830_14_gram22_right : Option (Grid 12) := box23830_14_gram22_rightRows.map Grid.ofRows
private theorem box23830_14_gram22_right_eq : splitChild? row23830Orientation.signs box23830_14_gram22_run0 0 0 1 11 (87293187909477) true = box23830_14_gram22_right := by decide +kernel

private def box23830_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram22_left.bind (run row23830Orientation.signs 29 0x76a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_14_gram23_run0 : Option (Grid 12) := box23830_14_gram23_run0Rows.map Grid.ofRows
private theorem box23830_14_gram23_run0_eq : (box23830_14_gram22_left.bind (run row23830Orientation.signs 29 0x76a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051)) = box23830_14_gram23_run0 := by decide +kernel

private theorem box23830_14_gram23_run : box23830_14_gram22_left.bind (run row23830Orientation.signs 29 0x76a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051) = box23830_14_gram23_run0 :=
  box23830_14_gram23_run0_eq

def box23830_14_gram23 : Tree 12 := .close 29 0x76a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051
private theorem box23830_14_gram23_checked : box23830_14_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram23_run (by decide +kernel)

private def box23830_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram22_right.bind (run row23830Orientation.signs 32 0x8176867576a46172764286b1867164b061b0b690b640654064a774a676a4904360727642743294b064b0b6906490742076a486534253904374324351405194b064b063b0b6907420b310425354b1b051))).map Grid.toRows)
private def box23830_14_gram24_run0 : Option (Grid 12) := box23830_14_gram24_run0Rows.map Grid.ofRows
private theorem box23830_14_gram24_run0_eq : (box23830_14_gram22_right.bind (run row23830Orientation.signs 32 0x8176867576a46172764286b1867164b061b0b690b640654064a774a676a4904360727642743294b064b0b6906490742076a486534253904374324351405194b064b063b0b6907420b310425354b1b051)) = box23830_14_gram24_run0 := by decide +kernel

private def box23830_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram24_run0.bind (run row23830Orientation.signs 8 0x8176867576a46172764286b1867164b0))).map Grid.toRows)
private def box23830_14_gram24_run32 : Option (Grid 12) := box23830_14_gram24_run32Rows.map Grid.ofRows
private theorem box23830_14_gram24_run32_eq : (box23830_14_gram24_run0.bind (run row23830Orientation.signs 8 0x8176867576a46172764286b1867164b0)) = box23830_14_gram24_run32 := by decide +kernel

private theorem box23830_14_gram24_run : box23830_14_gram22_right.bind (run row23830Orientation.signs 40 0x8176867576a46172764286b1867164b061b0b690b640654064a774a676a4904360727642743294b064b0b6906490742076a486534253904374324351405194b064b063b0b6907420b310425354b1b051) = box23830_14_gram24_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x8176867576a46172764286b1867164b061b0b690b640654064a774a676a4904360727642743294b064b0b6906490742076a486534253904374324351405194b064b063b0b6907420b310425354b1b051 box23830_14_gram24_run0_eq (box23830_14_gram24_run32_eq)

def box23830_14_gram24 : Tree 12 := .close 40 0x8176867576a46172764286b1867164b061b0b690b640654064a774a676a4904360727642743294b064b0b6906490742076a486534253904374324351405194b064b063b0b6907420b310425354b1b051
private theorem box23830_14_gram24_checked : box23830_14_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram24_run (by decide +kernel)

def box23830_14_gram22 : Tree 12 := .split 20 0x904370527532713294b086b99043703294b0b69071203210738570324351b0514051325021505310 1 11 (87293187909477) box23830_14_gram23 box23830_14_gram24
private theorem box23830_14_gram22_checked : box23830_14_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram22_run box23830_14_gram22_left_eq box23830_14_gram22_right_eq box23830_14_gram23_checked box23830_14_gram24_checked

private def box23830_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram21_right.bind (run row23830Orientation.signs 15 0x64907385904394b090437532703294b0321073854351b051405121505310))).map Grid.toRows)
private def box23830_14_gram25_run0 : Option (Grid 12) := box23830_14_gram25_run0Rows.map Grid.ofRows
private theorem box23830_14_gram25_run0_eq : (box23830_14_gram21_right.bind (run row23830Orientation.signs 15 0x64907385904394b090437532703294b0321073854351b051405121505310)) = box23830_14_gram25_run0 := by decide +kernel

private theorem box23830_14_gram25_run : box23830_14_gram21_right.bind (run row23830Orientation.signs 15 0x64907385904394b090437532703294b0321073854351b051405121505310) = box23830_14_gram25_run0 :=
  box23830_14_gram25_run0_eq

private def box23830_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram25_run0 0 0 1 11 (87293187909477) false).map Grid.toRows)
private def box23830_14_gram25_left : Option (Grid 12) := box23830_14_gram25_leftRows.map Grid.ofRows
private theorem box23830_14_gram25_left_eq : splitChild? row23830Orientation.signs box23830_14_gram25_run0 0 0 1 11 (87293187909477) false = box23830_14_gram25_left := by decide +kernel

private def box23830_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram25_run0 0 0 1 11 (87293187909477) true).map Grid.toRows)
private def box23830_14_gram25_right : Option (Grid 12) := box23830_14_gram25_rightRows.map Grid.ofRows
private theorem box23830_14_gram25_right_eq : splitChild? row23830Orientation.signs box23830_14_gram25_run0 0 0 1 11 (87293187909477) true = box23830_14_gram25_right := by decide +kernel

private def box23830_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram25_left.bind (run row23830Orientation.signs 27 0x76a4764264b0b69064a774a676a460727052764264b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_14_gram26_run0 : Option (Grid 12) := box23830_14_gram26_run0Rows.map Grid.ofRows
private theorem box23830_14_gram26_run0_eq : (box23830_14_gram25_left.bind (run row23830Orientation.signs 27 0x76a4764264b0b69064a774a676a460727052764264b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051)) = box23830_14_gram26_run0 := by decide +kernel

private theorem box23830_14_gram26_run : box23830_14_gram25_left.bind (run row23830Orientation.signs 27 0x76a4764264b0b69064a774a676a460727052764264b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051) = box23830_14_gram26_run0 :=
  box23830_14_gram26_run0_eq

def box23830_14_gram26 : Tree 12 := .close 27 0x76a4764264b0b69064a774a676a460727052764264b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051
private theorem box23830_14_gram26_checked : box23830_14_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram26_run (by decide +kernel)

private def box23830_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram25_right.bind (run row23830Orientation.signs 32 0xa07676a460a4a094a964a072764264b0b69064a774a6a296a27676a49043607270527642743294b064b0b69064909240742076a44253904374324351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_14_gram27_run0 : Option (Grid 12) := box23830_14_gram27_run0Rows.map Grid.ofRows
private theorem box23830_14_gram27_run0_eq : (box23830_14_gram25_right.bind (run row23830Orientation.signs 32 0xa07676a460a4a094a964a072764264b0b69064a774a6a296a27676a49043607270527642743294b064b0b69064909240742076a44253904374324351405194b064b0b6907420425354b1b051)) = box23830_14_gram27_run0 := by decide +kernel

private def box23830_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram27_run0.bind (run row23830Orientation.signs 6 0xa07676a460a4a094a964a072))).map Grid.toRows)
private def box23830_14_gram27_run32 : Option (Grid 12) := box23830_14_gram27_run32Rows.map Grid.ofRows
private theorem box23830_14_gram27_run32_eq : (box23830_14_gram27_run0.bind (run row23830Orientation.signs 6 0xa07676a460a4a094a964a072)) = box23830_14_gram27_run32 := by decide +kernel

private theorem box23830_14_gram27_run : box23830_14_gram25_right.bind (run row23830Orientation.signs 38 0xa07676a460a4a094a964a072764264b0b69064a774a6a296a27676a49043607270527642743294b064b0b69064909240742076a44253904374324351405194b064b0b6907420425354b1b051) = box23830_14_gram27_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0xa07676a460a4a094a964a072764264b0b69064a774a6a296a27676a49043607270527642743294b064b0b69064909240742076a44253904374324351405194b064b0b6907420425354b1b051 box23830_14_gram27_run0_eq (box23830_14_gram27_run32_eq)

def box23830_14_gram27 : Tree 12 := .close 38 0xa07676a460a4a094a964a072764264b0b69064a774a6a296a27676a49043607270527642743294b064b0b69064909240742076a44253904374324351405194b064b0b6907420425354b1b051
private theorem box23830_14_gram27_checked : box23830_14_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram27_run (by decide +kernel)

def box23830_14_gram25 : Tree 12 := .split 15 0x64907385904394b090437532703294b0321073854351b051405121505310 1 11 (87293187909477) box23830_14_gram26 box23830_14_gram27
private theorem box23830_14_gram25_checked : box23830_14_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram25_run box23830_14_gram25_left_eq box23830_14_gram25_right_eq box23830_14_gram26_checked box23830_14_gram27_checked

def box23830_14_gram21 : Tree 12 := .split 1 0x54b1 0 5 (182474960625252) box23830_14_gram22 box23830_14_gram25
private theorem box23830_14_gram21_checked : box23830_14_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram21_run box23830_14_gram21_left_eq box23830_14_gram21_right_eq box23830_14_gram22_checked box23830_14_gram25_checked

def box23830_14_gram17 : Tree 12 := .split 3 0xb720b0515310 1 11 (81973658304862) box23830_14_gram18 box23830_14_gram21
private theorem box23830_14_gram17_checked : box23830_14_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram17_run box23830_14_gram17_left_eq box23830_14_gram17_right_eq box23830_14_gram18_checked box23830_14_gram21_checked

def box23830_14_gram7 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box23830_14_gram8 box23830_14_gram17
theorem box23830_14_gram7_checked : box23830_14_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram7_run box23830_14_gram7_left_eq box23830_14_gram7_right_eq box23830_14_gram8_checked box23830_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
