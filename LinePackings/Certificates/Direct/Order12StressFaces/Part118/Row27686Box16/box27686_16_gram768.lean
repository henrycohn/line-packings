module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram768_run : box27686_16_gram767_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram767_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram767_left

private def box27686_16_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram767_left 0 0 1 7 (-45318166141761) false).map Grid.toRows)
private def box27686_16_gram768_left : Option (Grid 12) := box27686_16_gram768_leftRows.map Grid.ofRows
private theorem box27686_16_gram768_left_eq : splitChild? row27686Orientation.signs box27686_16_gram767_left 0 0 1 7 (-45318166141761) false = box27686_16_gram768_left := by decide +kernel

private def box27686_16_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram767_left 0 0 1 7 (-45318166141761) true).map Grid.toRows)
private def box27686_16_gram768_right : Option (Grid 12) := box27686_16_gram768_rightRows.map Grid.ofRows
private theorem box27686_16_gram768_right_eq : splitChild? row27686Orientation.signs box27686_16_gram767_left 0 0 1 7 (-45318166141761) true = box27686_16_gram768_right := by decide +kernel

private def box27686_16_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram768_left.bind (run row27686Orientation.signs 21 0x719891749783817387a19871973187319174819397839173987197319180917497839830807387a17031))).map Grid.toRows)
private def box27686_16_gram769_run0 : Option (Grid 12) := box27686_16_gram769_run0Rows.map Grid.ofRows
private theorem box27686_16_gram769_run0_eq : (box27686_16_gram768_left.bind (run row27686Orientation.signs 21 0x719891749783817387a19871973187319174819397839173987197319180917497839830807387a17031)) = box27686_16_gram769_run0 := by decide +kernel

private theorem box27686_16_gram769_run : box27686_16_gram768_left.bind (run row27686Orientation.signs 21 0x719891749783817387a19871973187319174819397839173987197319180917497839830807387a17031) = box27686_16_gram769_run0 :=
  box27686_16_gram769_run0_eq

def box27686_16_gram769 : Tree 12 := .close 21 0x719891749783817387a19871973187319174819397839173987197319180917497839830807387a17031
private theorem box27686_16_gram769_checked : box27686_16_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram769_run (by decide +kernel)

private def box27686_16_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram768_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_16_gram770_run0 : Option (Grid 12) := box27686_16_gram770_run0Rows.map Grid.ofRows
private theorem box27686_16_gram770_run0_eq : (box27686_16_gram768_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram770_run0 := by decide +kernel

private theorem box27686_16_gram770_run : box27686_16_gram768_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram770_run0 :=
  box27686_16_gram770_run0_eq

private def box27686_16_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram770_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram770_left : Option (Grid 12) := box27686_16_gram770_leftRows.map Grid.ofRows
private theorem box27686_16_gram770_left_eq : splitChild? row27686Orientation.signs box27686_16_gram770_run0 0 0 1 10 (45318166141760) false = box27686_16_gram770_left := by decide +kernel

private def box27686_16_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram770_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram770_right : Option (Grid 12) := box27686_16_gram770_rightRows.map Grid.ofRows
private theorem box27686_16_gram770_right_eq : splitChild? row27686Orientation.signs box27686_16_gram770_run0 0 0 1 10 (45318166141760) true = box27686_16_gram770_right := by decide +kernel

private def box27686_16_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram770_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_16_gram771_run0 : Option (Grid 12) := box27686_16_gram771_run0Rows.map Grid.ofRows
private theorem box27686_16_gram771_run0_eq : (box27686_16_gram770_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_16_gram771_run0 := by decide +kernel

private theorem box27686_16_gram771_run : box27686_16_gram770_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_16_gram771_run0 :=
  box27686_16_gram771_run0_eq

private def box27686_16_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram771_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram771_left : Option (Grid 12) := box27686_16_gram771_leftRows.map Grid.ofRows
private theorem box27686_16_gram771_left_eq : splitChild? row27686Orientation.signs box27686_16_gram771_run0 0 0 3 7 (75615993679327) false = box27686_16_gram771_left := by decide +kernel

private def box27686_16_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram771_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram771_right : Option (Grid 12) := box27686_16_gram771_rightRows.map Grid.ofRows
private theorem box27686_16_gram771_right_eq : splitChild? row27686Orientation.signs box27686_16_gram771_run0 0 0 3 7 (75615993679327) true = box27686_16_gram771_right := by decide +kernel

private def box27686_16_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram771_left.bind (run row27686Orientation.signs 10 0x978398302130321021738073637287a121303270))).map Grid.toRows)
private def box27686_16_gram772_run0 : Option (Grid 12) := box27686_16_gram772_run0Rows.map Grid.ofRows
private theorem box27686_16_gram772_run0_eq : (box27686_16_gram771_left.bind (run row27686Orientation.signs 10 0x978398302130321021738073637287a121303270)) = box27686_16_gram772_run0 := by decide +kernel

private theorem box27686_16_gram772_run : box27686_16_gram771_left.bind (run row27686Orientation.signs 10 0x978398302130321021738073637287a121303270) = box27686_16_gram772_run0 :=
  box27686_16_gram772_run0_eq

private def box27686_16_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram772_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram772_left : Option (Grid 12) := box27686_16_gram772_leftRows.map Grid.ofRows
private theorem box27686_16_gram772_left_eq : splitChild? row27686Orientation.signs box27686_16_gram772_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram772_left := by decide +kernel

private def box27686_16_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram772_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram772_right : Option (Grid 12) := box27686_16_gram772_rightRows.map Grid.ofRows
private theorem box27686_16_gram772_right_eq : splitChild? row27686Orientation.signs box27686_16_gram772_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram772_right := by decide +kernel

private def box27686_16_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram772_left.bind (run row27686Orientation.signs 9 0x917497839183817387a19871917491738173))).map Grid.toRows)
private def box27686_16_gram773_run0 : Option (Grid 12) := box27686_16_gram773_run0Rows.map Grid.ofRows
private theorem box27686_16_gram773_run0_eq : (box27686_16_gram772_left.bind (run row27686Orientation.signs 9 0x917497839183817387a19871917491738173)) = box27686_16_gram773_run0 := by decide +kernel

private theorem box27686_16_gram773_run : box27686_16_gram772_left.bind (run row27686Orientation.signs 9 0x917497839183817387a19871917491738173) = box27686_16_gram773_run0 :=
  box27686_16_gram773_run0_eq

def box27686_16_gram773 : Tree 12 := .close 9 0x917497839183817387a19871917491738173
private theorem box27686_16_gram773_checked : box27686_16_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram773_run (by decide +kernel)

private def box27686_16_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram772_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a67198408640213032106187608764a5b18381738073a65376536372607287a184a154715371849021303210b3a884a7b78381732173765387a175a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_16_gram774_run0 : Option (Grid 12) := box27686_16_gram774_run0Rows.map Grid.ofRows
private theorem box27686_16_gram774_run0_eq : (box27686_16_gram772_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a67198408640213032106187608764a5b18381738073a65376536372607287a184a154715371849021303210b3a884a7b78381732173765387a175a1a471a3715371407175417031)) = box27686_16_gram774_run0 := by decide +kernel

private def box27686_16_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram774_run0.bind (run row27686Orientation.signs 25 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a671984086402130))).map Grid.toRows)
private def box27686_16_gram774_run32 : Option (Grid 12) := box27686_16_gram774_run32Rows.map Grid.ofRows
private theorem box27686_16_gram774_run32_eq : (box27686_16_gram774_run0.bind (run row27686Orientation.signs 25 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a671984086402130)) = box27686_16_gram774_run32 := by decide +kernel

private theorem box27686_16_gram774_run : box27686_16_gram772_right.bind (run row27686Orientation.signs 57 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a67198408640213032106187608764a5b18381738073a65376536372607287a184a154715371849021303210b3a884a7b78381732173765387a175a1a471a3715371407175417031) = box27686_16_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a67198408640213032106187608764a5b18381738073a65376536372607287a184a154715371849021303210b3a884a7b78381732173765387a175a1a471a3715371407175417031 box27686_16_gram774_run0_eq (box27686_16_gram774_run32_eq)

def box27686_16_gram774 : Tree 12 := .close 57 0x31203287218782b6b276867363727632b78132106387b1846372763287a184a184902130321063a84081a67198408640213032106187608764a5b18381738073a65376536372607287a184a154715371849021303210b3a884a7b78381732173765387a175a1a471a3715371407175417031
private theorem box27686_16_gram774_checked : box27686_16_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram774_run (by decide +kernel)

def box27686_16_gram772 : Tree 12 := .split 10 0x978398302130321021738073637287a121303270 1 7 (-33774600269927) box27686_16_gram773 box27686_16_gram774
private theorem box27686_16_gram772_checked : box27686_16_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram771_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram772_run box27686_16_gram772_left_eq box27686_16_gram772_right_eq box27686_16_gram773_checked box27686_16_gram774_checked

private def box27686_16_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram771_right.bind (run row27686Orientation.signs 6 0x983080737653637287a13270))).map Grid.toRows)
private def box27686_16_gram775_run0 : Option (Grid 12) := box27686_16_gram775_run0Rows.map Grid.ofRows
private theorem box27686_16_gram775_run0_eq : (box27686_16_gram771_right.bind (run row27686Orientation.signs 6 0x983080737653637287a13270)) = box27686_16_gram775_run0 := by decide +kernel

private theorem box27686_16_gram775_run : box27686_16_gram771_right.bind (run row27686Orientation.signs 6 0x983080737653637287a13270) = box27686_16_gram775_run0 :=
  box27686_16_gram775_run0_eq

private def box27686_16_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram775_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram775_left : Option (Grid 12) := box27686_16_gram775_leftRows.map Grid.ofRows
private theorem box27686_16_gram775_left_eq : splitChild? row27686Orientation.signs box27686_16_gram775_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram775_left := by decide +kernel

private def box27686_16_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram775_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram775_right : Option (Grid 12) := box27686_16_gram775_rightRows.map Grid.ofRows
private theorem box27686_16_gram775_right_eq : splitChild? row27686Orientation.signs box27686_16_gram775_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram775_right := by decide +kernel

private def box27686_16_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram775_left.bind (run row27686Orientation.signs 12 0x987197417194917481939783918398719180917497838173))).map Grid.toRows)
private def box27686_16_gram776_run0 : Option (Grid 12) := box27686_16_gram776_run0Rows.map Grid.ofRows
private theorem box27686_16_gram776_run0_eq : (box27686_16_gram775_left.bind (run row27686Orientation.signs 12 0x987197417194917481939783918398719180917497838173)) = box27686_16_gram776_run0 := by decide +kernel

private theorem box27686_16_gram776_run : box27686_16_gram775_left.bind (run row27686Orientation.signs 12 0x987197417194917481939783918398719180917497838173) = box27686_16_gram776_run0 :=
  box27686_16_gram776_run0_eq

def box27686_16_gram776 : Tree 12 := .close 12 0x987197417194917481939783918398719180917497838173
private theorem box27686_16_gram776_checked : box27686_16_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram775_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram776_run (by decide +kernel)

private def box27686_16_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram775_right.bind (run row27686Orientation.signs 32 0x608764a5847381738073a653765387a1849063709830608781738073765387a15371754163708173765387a1327063203210b3a884a72173607275a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_16_gram777_run0 : Option (Grid 12) := box27686_16_gram777_run0Rows.map Grid.ofRows
private theorem box27686_16_gram777_run0_eq : (box27686_16_gram775_right.bind (run row27686Orientation.signs 32 0x608764a5847381738073a653765387a1849063709830608781738073765387a15371754163708173765387a1327063203210b3a884a72173607275a1a4715471a3715371407175417031)) = box27686_16_gram777_run0 := by decide +kernel

private def box27686_16_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram777_run0.bind (run row27686Orientation.signs 5 0x608764a5847381738073))).map Grid.toRows)
private def box27686_16_gram777_run32 : Option (Grid 12) := box27686_16_gram777_run32Rows.map Grid.ofRows
private theorem box27686_16_gram777_run32_eq : (box27686_16_gram777_run0.bind (run row27686Orientation.signs 5 0x608764a5847381738073)) = box27686_16_gram777_run32 := by decide +kernel

private theorem box27686_16_gram777_run : box27686_16_gram775_right.bind (run row27686Orientation.signs 37 0x608764a5847381738073a653765387a1849063709830608781738073765387a15371754163708173765387a1327063203210b3a884a72173607275a1a4715471a3715371407175417031) = box27686_16_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x608764a5847381738073a653765387a1849063709830608781738073765387a15371754163708173765387a1327063203210b3a884a72173607275a1a4715471a3715371407175417031 box27686_16_gram777_run0_eq (box27686_16_gram777_run32_eq)

private def box27686_16_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram777_run32 0 0 1 10 (33774600269926) false).map Grid.toRows)
private def box27686_16_gram777_left : Option (Grid 12) := box27686_16_gram777_leftRows.map Grid.ofRows
private theorem box27686_16_gram777_left_eq : splitChild? row27686Orientation.signs box27686_16_gram777_run32 0 0 1 10 (33774600269926) false = box27686_16_gram777_left := by decide +kernel

private def box27686_16_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram777_run32 0 0 1 10 (33774600269926) true).map Grid.toRows)
private def box27686_16_gram777_right : Option (Grid 12) := box27686_16_gram777_rightRows.map Grid.ofRows
private theorem box27686_16_gram777_right_eq : splitChild? row27686Orientation.signs box27686_16_gram777_run32 0 0 1 10 (33774600269926) true = box27686_16_gram777_right := by decide +kernel

private def box27686_16_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram777_left.bind (run row27686Orientation.signs 32 0x864086b996b8608798b664a58073a653763287a14081537175418490637098409640864096b86387608764a563759874978381738073a653765387a175a184a154a1a471a371a45163708640))).map Grid.toRows)
private def box27686_16_gram778_run0 : Option (Grid 12) := box27686_16_gram778_run0Rows.map Grid.ofRows
private theorem box27686_16_gram778_run0_eq : (box27686_16_gram777_left.bind (run row27686Orientation.signs 32 0x864086b996b8608798b664a58073a653763287a14081537175418490637098409640864096b86387608764a563759874978381738073a653765387a175a184a154a1a471a371a45163708640)) = box27686_16_gram778_run0 := by decide +kernel

private def box27686_16_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram778_run0.bind (run row27686Orientation.signs 6 0x864086b996b8608798b664a5))).map Grid.toRows)
private def box27686_16_gram778_run32 : Option (Grid 12) := box27686_16_gram778_run32Rows.map Grid.ofRows
private theorem box27686_16_gram778_run32_eq : (box27686_16_gram778_run0.bind (run row27686Orientation.signs 6 0x864086b996b8608798b664a5)) = box27686_16_gram778_run32 := by decide +kernel

private theorem box27686_16_gram778_run : box27686_16_gram777_left.bind (run row27686Orientation.signs 38 0x864086b996b8608798b664a58073a653763287a14081537175418490637098409640864096b86387608764a563759874978381738073a653765387a175a184a154a1a471a371a45163708640) = box27686_16_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x864086b996b8608798b664a58073a653763287a14081537175418490637098409640864096b86387608764a563759874978381738073a653765387a175a184a154a1a471a371a45163708640 box27686_16_gram778_run0_eq (box27686_16_gram778_run32_eq)

def box27686_16_gram778 : Tree 12 := .close 38 0x864086b996b8608798b664a58073a653763287a14081537175418490637098409640864096b86387608764a563759874978381738073a653765387a175a184a154a1a471a371a45163708640
private theorem box27686_16_gram778_checked : box27686_16_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram778_run (by decide +kernel)

private def box27686_16_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram777_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25387a186406087b586528664a585738273527381738073a653765340818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram779_run0 : Option (Grid 12) := box27686_16_gram779_run0Rows.map Grid.ofRows
private theorem box27686_16_gram779_run0_eq : (box27686_16_gram777_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25387a186406087b586528664a585738273527381738073a653765340818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371)) = box27686_16_gram779_run0 := by decide +kernel

private def box27686_16_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram779_run0.bind (run row27686Orientation.signs 4 0x31203287218782b6))).map Grid.toRows)
private def box27686_16_gram779_run32 : Option (Grid 12) := box27686_16_gram779_run32Rows.map Grid.ofRows
private theorem box27686_16_gram779_run32_eq : (box27686_16_gram779_run0.bind (run row27686Orientation.signs 4 0x31203287218782b6)) = box27686_16_gram779_run32 := by decide +kernel

private theorem box27686_16_gram779_run : box27686_16_gram777_right.bind (run row27686Orientation.signs 36 0x31203287218782b6b25387a186406087b586528664a585738273527381738073a653765340818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371) = box27686_16_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x31203287218782b6b25387a186406087b586528664a585738273527381738073a653765340818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371 box27686_16_gram779_run0_eq (box27686_16_gram779_run32_eq)

def box27686_16_gram779 : Tree 12 := .close 36 0x31203287218782b6b25387a186406087b586528664a585738273527381738073a653765340818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371
private theorem box27686_16_gram779_checked : box27686_16_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram777_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram779_run (by decide +kernel)

def box27686_16_gram777 : Tree 12 := .split 37 0x608764a5847381738073a653765387a1849063709830608781738073765387a15371754163708173765387a1327063203210b3a884a72173607275a1a4715471a3715371407175417031 1 10 (33774600269926) box27686_16_gram778 box27686_16_gram779
private theorem box27686_16_gram777_checked : box27686_16_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram777_run box27686_16_gram777_left_eq box27686_16_gram777_right_eq box27686_16_gram778_checked box27686_16_gram779_checked

def box27686_16_gram775 : Tree 12 := .split 6 0x983080737653637287a13270 1 7 (-33774600269927) box27686_16_gram776 box27686_16_gram777
private theorem box27686_16_gram775_checked : box27686_16_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram771_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram775_run box27686_16_gram775_left_eq box27686_16_gram775_right_eq box27686_16_gram776_checked box27686_16_gram777_checked

def box27686_16_gram771 : Tree 12 := .split 1 0x75a1 3 7 (75615993679327) box27686_16_gram772 box27686_16_gram775
private theorem box27686_16_gram771_checked : box27686_16_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram770_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram771_run box27686_16_gram771_left_eq box27686_16_gram771_right_eq box27686_16_gram772_checked box27686_16_gram775_checked

private def box27686_16_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram770_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_16_gram780_run0 : Option (Grid 12) := box27686_16_gram780_run0Rows.map Grid.ofRows
private theorem box27686_16_gram780_run0_eq : (box27686_16_gram770_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_16_gram780_run0 := by decide +kernel

private theorem box27686_16_gram780_run : box27686_16_gram770_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_16_gram780_run0 :=
  box27686_16_gram780_run0_eq

private def box27686_16_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram780_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram780_left : Option (Grid 12) := box27686_16_gram780_leftRows.map Grid.ofRows
private theorem box27686_16_gram780_left_eq : splitChild? row27686Orientation.signs box27686_16_gram780_run0 0 0 3 7 (75615993679327) false = box27686_16_gram780_left := by decide +kernel

private def box27686_16_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram780_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram780_right : Option (Grid 12) := box27686_16_gram780_rightRows.map Grid.ofRows
private theorem box27686_16_gram780_right_eq : splitChild? row27686Orientation.signs box27686_16_gram780_run0 0 0 3 7 (75615993679327) true = box27686_16_gram780_right := by decide +kernel

private def box27686_16_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram780_left.bind (run row27686Orientation.signs 12 0x3210978321739830213032102173807387a1817370313270))).map Grid.toRows)
private def box27686_16_gram781_run0 : Option (Grid 12) := box27686_16_gram781_run0Rows.map Grid.ofRows
private theorem box27686_16_gram781_run0_eq : (box27686_16_gram780_left.bind (run row27686Orientation.signs 12 0x3210978321739830213032102173807387a1817370313270)) = box27686_16_gram781_run0 := by decide +kernel

private theorem box27686_16_gram781_run : box27686_16_gram780_left.bind (run row27686Orientation.signs 12 0x3210978321739830213032102173807387a1817370313270) = box27686_16_gram781_run0 :=
  box27686_16_gram781_run0_eq

private def box27686_16_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram781_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram781_left : Option (Grid 12) := box27686_16_gram781_leftRows.map Grid.ofRows
private theorem box27686_16_gram781_left_eq : splitChild? row27686Orientation.signs box27686_16_gram781_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram781_left := by decide +kernel

private def box27686_16_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram781_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram781_right : Option (Grid 12) := box27686_16_gram781_rightRows.map Grid.ofRows
private theorem box27686_16_gram781_right_eq : splitChild? row27686Orientation.signs box27686_16_gram781_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram781_right := by decide +kernel

private def box27686_16_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram781_left.bind (run row27686Orientation.signs 18 0x9871974171949174819397839183817387a1917481939783817387a19871973191749173))).map Grid.toRows)
private def box27686_16_gram782_run0 : Option (Grid 12) := box27686_16_gram782_run0Rows.map Grid.ofRows
private theorem box27686_16_gram782_run0_eq : (box27686_16_gram781_left.bind (run row27686Orientation.signs 18 0x9871974171949174819397839183817387a1917481939783817387a19871973191749173)) = box27686_16_gram782_run0 := by decide +kernel

private theorem box27686_16_gram782_run : box27686_16_gram781_left.bind (run row27686Orientation.signs 18 0x9871974171949174819397839183817387a1917481939783817387a19871973191749173) = box27686_16_gram782_run0 :=
  box27686_16_gram782_run0_eq

def box27686_16_gram782 : Tree 12 := .close 18 0x9871974171949174819397839183817387a1917481939783817387a19871973191749173
private theorem box27686_16_gram782_checked : box27686_16_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram782_run (by decide +kernel)

private def box27686_16_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram781_right.bind (run row27686Orientation.signs 25 0x8173637287a1849032108173765387a1213032102130632032108571847153712130321081732173607275a1437140717031))).map Grid.toRows)
private def box27686_16_gram783_run0 : Option (Grid 12) := box27686_16_gram783_run0Rows.map Grid.ofRows
private theorem box27686_16_gram783_run0_eq : (box27686_16_gram781_right.bind (run row27686Orientation.signs 25 0x8173637287a1849032108173765387a1213032102130632032108571847153712130321081732173607275a1437140717031)) = box27686_16_gram783_run0 := by decide +kernel

private theorem box27686_16_gram783_run : box27686_16_gram781_right.bind (run row27686Orientation.signs 25 0x8173637287a1849032108173765387a1213032102130632032108571847153712130321081732173607275a1437140717031) = box27686_16_gram783_run0 :=
  box27686_16_gram783_run0_eq

private def box27686_16_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram783_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram783_left : Option (Grid 12) := box27686_16_gram783_leftRows.map Grid.ofRows
private theorem box27686_16_gram783_left_eq : splitChild? row27686Orientation.signs box27686_16_gram783_run0 0 0 1 10 (56861732013594) false = box27686_16_gram783_left := by decide +kernel

private def box27686_16_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram783_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram783_right : Option (Grid 12) := box27686_16_gram783_rightRows.map Grid.ofRows
private theorem box27686_16_gram783_right_eq : splitChild? row27686Orientation.signs box27686_16_gram783_run0 0 0 1 10 (56861732013594) true = box27686_16_gram783_right := by decide +kernel

private def box27686_16_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram783_left.bind (run row27686Orientation.signs 32 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b183867385738273527381738073a65363526152763287a185a184a1408154716371537184909840b3a843a761a5a685b783857352738173807387a185a175a184a1a471a371))).map Grid.toRows)
private def box27686_16_gram784_run0 : Option (Grid 12) := box27686_16_gram784_run0Rows.map Grid.ofRows
private theorem box27686_16_gram784_run0_eq : (box27686_16_gram783_left.bind (run row27686Orientation.signs 32 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b183867385738273527381738073a65363526152763287a185a184a1408154716371537184909840b3a843a761a5a685b783857352738173807387a185a175a184a1a471a371)) = box27686_16_gram784_run0 := by decide +kernel

private def box27686_16_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram784_run0.bind (run row27686Orientation.signs 32 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b18386738573))).map Grid.toRows)
private def box27686_16_gram784_run32 : Option (Grid 12) := box27686_16_gram784_run32Rows.map Grid.ofRows
private theorem box27686_16_gram784_run32_eq : (box27686_16_gram784_run0.bind (run row27686Orientation.signs 32 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b18386738573)) = box27686_16_gram784_run32 := by decide +kernel

private def box27686_16_gram784_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram784_run32.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_16_gram784_run64 : Option (Grid 12) := box27686_16_gram784_run64Rows.map Grid.ofRows
private theorem box27686_16_gram784_run64_eq : (box27686_16_gram784_run32.bind (run row27686Orientation.signs 1 0x8621)) = box27686_16_gram784_run64 := by decide +kernel

private theorem box27686_16_gram784_run : box27686_16_gram783_left.bind (run row27686Orientation.signs 65 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b183867385738273527381738073a65363526152763287a185a184a1408154716371537184909840b3a843a761a5a685b783857352738173807387a185a175a184a1a471a371) = box27686_16_gram784_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b183867385738273527381738073a65363526152763287a185a184a1408154716371537184909840b3a843a761a5a685b783857352738173807387a185a175a184a1a471a371 box27686_16_gram784_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b18386738573 box27686_16_gram784_run32_eq (box27686_16_gram784_run64_eq))

def box27686_16_gram784 : Tree 12 := .close 65 0x862186b996b8218798b682b62186b27681766175826596749783867382738173617364536352763287a1b7816451984096b863a8618752868265b184b183867385738273527381738073a65363526152763287a185a184a1408154716371537184909840b3a843a761a5a685b783857352738173807387a185a175a184a1a471a371
private theorem box27686_16_gram784_checked : box27686_16_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram784_run (by decide +kernel)

private def box27686_16_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram783_right.bind (run row27686Orientation.signs 25 0x218681766175826586738573827361736352763287a163a8528686a5a685857382738173a6536352527387a185a175a1a371))).map Grid.toRows)
private def box27686_16_gram785_run0 : Option (Grid 12) := box27686_16_gram785_run0Rows.map Grid.ofRows
private theorem box27686_16_gram785_run0_eq : (box27686_16_gram783_right.bind (run row27686Orientation.signs 25 0x218681766175826586738573827361736352763287a163a8528686a5a685857382738173a6536352527387a185a175a1a371)) = box27686_16_gram785_run0 := by decide +kernel

private theorem box27686_16_gram785_run : box27686_16_gram783_right.bind (run row27686Orientation.signs 25 0x218681766175826586738573827361736352763287a163a8528686a5a685857382738173a6536352527387a185a175a1a371) = box27686_16_gram785_run0 :=
  box27686_16_gram785_run0_eq

def box27686_16_gram785 : Tree 12 := .close 25 0x218681766175826586738573827361736352763287a163a8528686a5a685857382738173a6536352527387a185a175a1a371
private theorem box27686_16_gram785_checked : box27686_16_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram783_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram785_run (by decide +kernel)

def box27686_16_gram783 : Tree 12 := .split 25 0x8173637287a1849032108173765387a1213032102130632032108571847153712130321081732173607275a1437140717031 1 10 (56861732013594) box27686_16_gram784 box27686_16_gram785
private theorem box27686_16_gram783_checked : box27686_16_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram783_run box27686_16_gram783_left_eq box27686_16_gram783_right_eq box27686_16_gram784_checked box27686_16_gram785_checked

def box27686_16_gram781 : Tree 12 := .split 12 0x3210978321739830213032102173807387a1817370313270 1 7 (-33774600269927) box27686_16_gram782 box27686_16_gram783
private theorem box27686_16_gram781_checked : box27686_16_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram781_run box27686_16_gram781_left_eq box27686_16_gram781_right_eq box27686_16_gram782_checked box27686_16_gram783_checked

private def box27686_16_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram780_right.bind (run row27686Orientation.signs 3 0x978398308073))).map Grid.toRows)
private def box27686_16_gram786_run0 : Option (Grid 12) := box27686_16_gram786_run0Rows.map Grid.ofRows
private theorem box27686_16_gram786_run0_eq : (box27686_16_gram780_right.bind (run row27686Orientation.signs 3 0x978398308073)) = box27686_16_gram786_run0 := by decide +kernel

private theorem box27686_16_gram786_run : box27686_16_gram780_right.bind (run row27686Orientation.signs 3 0x978398308073) = box27686_16_gram786_run0 :=
  box27686_16_gram786_run0_eq

private def box27686_16_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram786_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram786_left : Option (Grid 12) := box27686_16_gram786_leftRows.map Grid.ofRows
private theorem box27686_16_gram786_left_eq : splitChild? row27686Orientation.signs box27686_16_gram786_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram786_left := by decide +kernel

private def box27686_16_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram786_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram786_right : Option (Grid 12) := box27686_16_gram786_rightRows.map Grid.ofRows
private theorem box27686_16_gram786_right_eq : splitChild? row27686Orientation.signs box27686_16_gram786_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram786_right := by decide +kernel

private def box27686_16_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram786_left.bind (run row27686Orientation.signs 32 0x8741849098407194819391838173807387a1408190319174849381939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram787_run0 : Option (Grid 12) := box27686_16_gram787_run0Rows.map Grid.ofRows
private theorem box27686_16_gram787_run0_eq : (box27686_16_gram786_left.bind (run row27686Orientation.signs 32 0x8741849098407194819391838173807387a1408190319174849381939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031)) = box27686_16_gram787_run0 := by decide +kernel

private theorem box27686_16_gram787_run : box27686_16_gram786_left.bind (run row27686Orientation.signs 32 0x8741849098407194819391838173807387a1408190319174849381939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031) = box27686_16_gram787_run0 :=
  box27686_16_gram787_run0_eq

def box27686_16_gram787 : Tree 12 := .close 32 0x8741849098407194819391838173807387a1408190319174849381939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031
private theorem box27686_16_gram787_checked : box27686_16_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram787_run (by decide +kernel)

private def box27686_16_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram786_right.bind (run row27686Orientation.signs 8 0x6072817376536372327075a140717031))).map Grid.toRows)
private def box27686_16_gram788_run0 : Option (Grid 12) := box27686_16_gram788_run0Rows.map Grid.ofRows
private theorem box27686_16_gram788_run0_eq : (box27686_16_gram786_right.bind (run row27686Orientation.signs 8 0x6072817376536372327075a140717031)) = box27686_16_gram788_run0 := by decide +kernel

private theorem box27686_16_gram788_run : box27686_16_gram786_right.bind (run row27686Orientation.signs 8 0x6072817376536372327075a140717031) = box27686_16_gram788_run0 :=
  box27686_16_gram788_run0_eq

private def box27686_16_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram788_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram788_left : Option (Grid 12) := box27686_16_gram788_leftRows.map Grid.ofRows
private theorem box27686_16_gram788_left_eq : splitChild? row27686Orientation.signs box27686_16_gram788_run0 0 0 1 10 (56861732013594) false = box27686_16_gram788_left := by decide +kernel

private def box27686_16_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram788_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram788_right : Option (Grid 12) := box27686_16_gram788_rightRows.map Grid.ofRows
private theorem box27686_16_gram788_right_eq : splitChild? row27686Orientation.signs box27686_16_gram788_run0 0 0 1 10 (56861732013594) true = box27686_16_gram788_right := by decide +kernel

private def box27686_16_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram788_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a140816451849063709840864064a5527381738073a65376536372607287a184a15471537184909830847561758573847381738073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_16_gram789_run0 : Option (Grid 12) := box27686_16_gram789_run0Rows.map Grid.ofRows
private theorem box27686_16_gram789_run0_eq : (box27686_16_gram788_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a140816451849063709840864064a5527381738073a65376536372607287a184a15471537184909830847561758573847381738073765387a175a154a1a471a3716320)) = box27686_16_gram789_run0 := by decide +kernel

private def box27686_16_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram789_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a14081))).map Grid.toRows)
private def box27686_16_gram789_run32 : Option (Grid 12) := box27686_16_gram789_run32Rows.map Grid.ofRows
private theorem box27686_16_gram789_run32_eq : (box27686_16_gram789_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a14081)) = box27686_16_gram789_run32 := by decide +kernel

private def box27686_16_gram789_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram789_run32.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840))).map Grid.toRows)
private def box27686_16_gram789_run64 : Option (Grid 12) := box27686_16_gram789_run64Rows.map Grid.ofRows
private theorem box27686_16_gram789_run64_eq : (box27686_16_gram789_run32.bind (run row27686Orientation.signs 32 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840)) = box27686_16_gram789_run64 := by decide +kernel

private def box27686_16_gram789_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram789_run64.bind (run row27686Orientation.signs 10 0x70627681608186b996b8618798b6617586738173))).map Grid.toRows)
private def box27686_16_gram789_run96 : Option (Grid 12) := box27686_16_gram789_run96Rows.map Grid.ofRows
private theorem box27686_16_gram789_run96_eq : (box27686_16_gram789_run64.bind (run row27686Orientation.signs 10 0x70627681608186b996b8618798b6617586738173)) = box27686_16_gram789_run96 := by decide +kernel

private theorem box27686_16_gram789_run : box27686_16_gram788_left.bind (run row27686Orientation.signs 106 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a140816451849063709840864064a5527381738073a65376536372607287a184a15471537184909830847561758573847381738073765387a175a154a1a471a3716320) = box27686_16_gram789_run96 :=
  run_from_eq row27686Orientation.signs 32 74 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a140816451849063709840864064a5527381738073a65376536372607287a184a15471537184909830847561758573847381738073765387a175a154a1a471a3716320 box27686_16_gram789_run0_eq (run_from_eq row27686Orientation.signs 32 42 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a14081 box27686_16_gram789_run32_eq (run_from_eq row27686Orientation.signs 32 10 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840 box27686_16_gram789_run64_eq (box27686_16_gram789_run96_eq)))

def box27686_16_gram789 : Tree 12 := .close 106 0x70627681608186b996b8618798b6617586738173807396536352763287a19541984096b86387528682659183867385738273817380736352763287a185a184a16387528685738273917363527632849063709840864063a860875286978381738073a6536372763287a184a140816451849063709840864063a864a561a5a6858573827381738073a653765387a185a184a140816451849063709840864064a5527381738073a65376536372607287a184a15471537184909830847561758573847381738073765387a175a154a1a471a3716320
private theorem box27686_16_gram789_checked : box27686_16_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram789_run (by decide +kernel)

private def box27686_16_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram788_right.bind (run row27686Orientation.signs 32 0x63a8864040816451849064a561a5a685978385a184a185738173807387a140818173a653635287a152738173607287a184a1547153718490983084a781738073765387a175a1a471a3716320))).map Grid.toRows)
private def box27686_16_gram790_run0 : Option (Grid 12) := box27686_16_gram790_run0Rows.map Grid.ofRows
private theorem box27686_16_gram790_run0_eq : (box27686_16_gram788_right.bind (run row27686Orientation.signs 32 0x63a8864040816451849064a561a5a685978385a184a185738173807387a140818173a653635287a152738173607287a184a1547153718490983084a781738073765387a175a1a471a3716320)) = box27686_16_gram790_run0 := by decide +kernel

private def box27686_16_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram790_run0.bind (run row27686Orientation.signs 6 0x63a8864040816451849064a5))).map Grid.toRows)
private def box27686_16_gram790_run32 : Option (Grid 12) := box27686_16_gram790_run32Rows.map Grid.ofRows
private theorem box27686_16_gram790_run32_eq : (box27686_16_gram790_run0.bind (run row27686Orientation.signs 6 0x63a8864040816451849064a5)) = box27686_16_gram790_run32 := by decide +kernel

private theorem box27686_16_gram790_run : box27686_16_gram788_right.bind (run row27686Orientation.signs 38 0x63a8864040816451849064a561a5a685978385a184a185738173807387a140818173a653635287a152738173607287a184a1547153718490983084a781738073765387a175a1a471a3716320) = box27686_16_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a8864040816451849064a561a5a685978385a184a185738173807387a140818173a653635287a152738173607287a184a1547153718490983084a781738073765387a175a1a471a3716320 box27686_16_gram790_run0_eq (box27686_16_gram790_run32_eq)

private def box27686_16_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram790_run32 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram790_left : Option (Grid 12) := box27686_16_gram790_leftRows.map Grid.ofRows
private theorem box27686_16_gram790_left_eq : splitChild? row27686Orientation.signs box27686_16_gram790_run32 0 0 3 7 (81584725255150) false = box27686_16_gram790_left := by decide +kernel

private def box27686_16_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram790_run32 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram790_right : Option (Grid 12) := box27686_16_gram790_rightRows.map Grid.ofRows
private theorem box27686_16_gram790_right_eq : splitChild? row27686Orientation.signs box27686_16_gram790_run32 0 0 3 7 (81584725255150) true = box27686_16_gram790_right := by decide +kernel

private def box27686_16_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram790_left.bind (run row27686Orientation.signs 22 0x8562865285a15286826586738573827381736352763287a185a1321063a8a6858573527381732173a3715371))).map Grid.toRows)
private def box27686_16_gram791_run0 : Option (Grid 12) := box27686_16_gram791_run0Rows.map Grid.ofRows
private theorem box27686_16_gram791_run0_eq : (box27686_16_gram790_left.bind (run row27686Orientation.signs 22 0x8562865285a15286826586738573827381736352763287a185a1321063a8a6858573527381732173a3715371)) = box27686_16_gram791_run0 := by decide +kernel

private theorem box27686_16_gram791_run : box27686_16_gram790_left.bind (run row27686Orientation.signs 22 0x8562865285a15286826586738573827381736352763287a185a1321063a8a6858573527381732173a3715371) = box27686_16_gram791_run0 :=
  box27686_16_gram791_run0_eq

def box27686_16_gram791 : Tree 12 := .close 22 0x8562865285a15286826586738573827381736352763287a185a1321063a8a6858573527381732173a3715371
private theorem box27686_16_gram791_checked : box27686_16_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram790_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram791_run (by decide +kernel)

private def box27686_16_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram790_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541762196b86387618752866175826597839183867385738273527381732173763287a13270984063a8a68586738573917381738073a65376536352a371537170313270))).map Grid.toRows)
private def box27686_16_gram792_run0 : Option (Grid 12) := box27686_16_gram792_run0Rows.map Grid.ofRows
private theorem box27686_16_gram792_run0_eq : (box27686_16_gram790_right.bind (run row27686Orientation.signs 32 0x98b6867396536352763296719541762196b86387618752866175826597839183867385738273527381732173763287a13270984063a8a68586738573917381738073a65376536352a371537170313270)) = box27686_16_gram792_run0 := by decide +kernel

private def box27686_16_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram792_run0.bind (run row27686Orientation.signs 8 0x98b68673965363527632967195417621))).map Grid.toRows)
private def box27686_16_gram792_run32 : Option (Grid 12) := box27686_16_gram792_run32Rows.map Grid.ofRows
private theorem box27686_16_gram792_run32_eq : (box27686_16_gram792_run0.bind (run row27686Orientation.signs 8 0x98b68673965363527632967195417621)) = box27686_16_gram792_run32 := by decide +kernel

private theorem box27686_16_gram792_run : box27686_16_gram790_right.bind (run row27686Orientation.signs 40 0x98b6867396536352763296719541762196b86387618752866175826597839183867385738273527381732173763287a13270984063a8a68586738573917381738073a65376536352a371537170313270) = box27686_16_gram792_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6867396536352763296719541762196b86387618752866175826597839183867385738273527381732173763287a13270984063a8a68586738573917381738073a65376536352a371537170313270 box27686_16_gram792_run0_eq (box27686_16_gram792_run32_eq)

def box27686_16_gram792 : Tree 12 := .close 40 0x98b6867396536352763296719541762196b86387618752866175826597839183867385738273527381732173763287a13270984063a8a68586738573917381738073a65376536352a371537170313270
private theorem box27686_16_gram792_checked : box27686_16_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram790_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram792_run (by decide +kernel)

def box27686_16_gram790 : Tree 12 := .split 38 0x63a8864040816451849064a561a5a685978385a184a185738173807387a140818173a653635287a152738173607287a184a1547153718490983084a781738073765387a175a1a471a3716320 3 7 (81584725255150) box27686_16_gram791 box27686_16_gram792
private theorem box27686_16_gram790_checked : box27686_16_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram790_run box27686_16_gram790_left_eq box27686_16_gram790_right_eq box27686_16_gram791_checked box27686_16_gram792_checked

def box27686_16_gram788 : Tree 12 := .split 8 0x6072817376536372327075a140717031 1 10 (56861732013594) box27686_16_gram789 box27686_16_gram790
private theorem box27686_16_gram788_checked : box27686_16_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram786_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram788_run box27686_16_gram788_left_eq box27686_16_gram788_right_eq box27686_16_gram789_checked box27686_16_gram790_checked

def box27686_16_gram786 : Tree 12 := .split 3 0x978398308073 1 7 (-33774600269927) box27686_16_gram787 box27686_16_gram788
private theorem box27686_16_gram786_checked : box27686_16_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram780_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram786_run box27686_16_gram786_left_eq box27686_16_gram786_right_eq box27686_16_gram787_checked box27686_16_gram788_checked

def box27686_16_gram780 : Tree 12 := .split 1 0x87a1 3 7 (75615993679327) box27686_16_gram781 box27686_16_gram786
private theorem box27686_16_gram780_checked : box27686_16_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram770_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram780_run box27686_16_gram780_left_eq box27686_16_gram780_right_eq box27686_16_gram781_checked box27686_16_gram786_checked

def box27686_16_gram770 : Tree 12 := .split 1 0x7031 1 10 (45318166141760) box27686_16_gram771 box27686_16_gram780
private theorem box27686_16_gram770_checked : box27686_16_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram770_run box27686_16_gram770_left_eq box27686_16_gram770_right_eq box27686_16_gram771_checked box27686_16_gram780_checked

def box27686_16_gram768 : Tree 12 := .split 0 0x0 1 7 (-45318166141761) box27686_16_gram769 box27686_16_gram770
theorem box27686_16_gram768_checked : box27686_16_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram768_run box27686_16_gram768_left_eq box27686_16_gram768_right_eq box27686_16_gram769_checked box27686_16_gram770_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
