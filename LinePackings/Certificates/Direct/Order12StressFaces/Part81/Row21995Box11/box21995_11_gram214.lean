module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram214_run : box21995_11_gram213_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram213_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram213_left

private def box21995_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram213_left 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram214_left : Option (Grid 12) := box21995_11_gram214_leftRows.map Grid.ofRows
private theorem box21995_11_gram214_left_eq : splitChild? row21995Orientation.signs box21995_11_gram213_left 0 0 0 5 (175995856655868) false = box21995_11_gram214_left := by decide +kernel

private def box21995_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram213_left 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram214_right : Option (Grid 12) := box21995_11_gram214_rightRows.map Grid.ofRows
private theorem box21995_11_gram214_right_eq : splitChild? row21995Orientation.signs box21995_11_gram213_left 0 0 0 5 (175995856655868) true = box21995_11_gram214_right := by decide +kernel

private def box21995_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram214_left.bind (run row21995Orientation.signs 23 0x713221307120321082537053213032107385753221303210738575322130321073858053a0b2b251b05121505310))).map Grid.toRows)
private def box21995_11_gram215_run0 : Option (Grid 12) := box21995_11_gram215_run0Rows.map Grid.ofRows
private theorem box21995_11_gram215_run0_eq : (box21995_11_gram214_left.bind (run row21995Orientation.signs 23 0x713221307120321082537053213032107385753221303210738575322130321073858053a0b2b251b05121505310)) = box21995_11_gram215_run0 := by decide +kernel

private theorem box21995_11_gram215_run : box21995_11_gram214_left.bind (run row21995Orientation.signs 23 0x713221307120321082537053213032107385753221303210738575322130321073858053a0b2b251b05121505310) = box21995_11_gram215_run0 :=
  box21995_11_gram215_run0_eq

private def box21995_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram215_run0 0 0 1 11 (120649808104178) false).map Grid.toRows)
private def box21995_11_gram215_left : Option (Grid 12) := box21995_11_gram215_leftRows.map Grid.ofRows
private theorem box21995_11_gram215_left_eq : splitChild? row21995Orientation.signs box21995_11_gram215_run0 0 0 1 11 (120649808104178) false = box21995_11_gram215_left := by decide +kernel

private def box21995_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram215_run0 0 0 1 11 (120649808104178) true).map Grid.toRows)
private def box21995_11_gram215_right : Option (Grid 12) := box21995_11_gram215_rightRows.map Grid.ofRows
private theorem box21995_11_gram215_right_eq : splitChild? row21995Orientation.signs box21995_11_gram215_run0 0 0 1 11 (120649808104178) true = box21995_11_gram215_right := by decide +kernel

private def box21995_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram215_left.bind (run row21995Orientation.signs 8 0xb69060b2b69060b2b69090b1b251b051))).map Grid.toRows)
private def box21995_11_gram216_run0 : Option (Grid 12) := box21995_11_gram216_run0Rows.map Grid.ofRows
private theorem box21995_11_gram216_run0_eq : (box21995_11_gram215_left.bind (run row21995Orientation.signs 8 0xb69060b2b69060b2b69090b1b251b051)) = box21995_11_gram216_run0 := by decide +kernel

private theorem box21995_11_gram216_run : box21995_11_gram215_left.bind (run row21995Orientation.signs 8 0xb69060b2b69060b2b69090b1b251b051) = box21995_11_gram216_run0 :=
  box21995_11_gram216_run0_eq

private def box21995_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram216_run0 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram216_left : Option (Grid 12) := box21995_11_gram216_leftRows.map Grid.ofRows
private theorem box21995_11_gram216_left_eq : splitChild? row21995Orientation.signs box21995_11_gram216_run0 0 0 0 5 (170624980428228) false = box21995_11_gram216_left := by decide +kernel

private def box21995_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram216_run0 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram216_right : Option (Grid 12) := box21995_11_gram216_rightRows.map Grid.ofRows
private theorem box21995_11_gram216_right_eq : splitChild? row21995Orientation.signs box21995_11_gram216_run0 0 0 0 5 (170624980428228) true = box21995_11_gram216_right := by decide +kernel

private def box21995_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram216_left.bind (run row21995Orientation.signs 32 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b73276919781b251b3217321a6b091b061b0b690b46021307120321097b8a087738598b380b37053a8b2a0b260b2b7327532713290b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_11_gram217_run0 : Option (Grid 12) := box21995_11_gram217_run0Rows.map Grid.ofRows
private theorem box21995_11_gram217_run0_eq : (box21995_11_gram216_left.bind (run row21995Orientation.signs 32 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b73276919781b251b3217321a6b091b061b0b690b46021307120321097b8a087738598b380b37053a8b2a0b260b2b7327532713290b1b351b251b051b32121505310)) = box21995_11_gram217_run0 := by decide +kernel

private def box21995_11_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram217_run0.bind (run row21995Orientation.signs 23 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b732))).map Grid.toRows)
private def box21995_11_gram217_run32 : Option (Grid 12) := box21995_11_gram217_run32Rows.map Grid.ofRows
private theorem box21995_11_gram217_run32_eq : (box21995_11_gram217_run0.bind (run row21995Orientation.signs 23 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b732)) = box21995_11_gram217_run32 := by decide +kernel

private theorem box21995_11_gram217_run : box21995_11_gram216_left.bind (run row21995Orientation.signs 55 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b73276919781b251b3217321a6b091b061b0b690b46021307120321097b8a087738598b380b37053a8b2a0b260b2b7327532713290b1b351b251b051b32121505310) = box21995_11_gram217_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b73276919781b251b3217321a6b091b061b0b690b46021307120321097b8a087738598b380b37053a8b2a0b260b2b7327532713290b1b351b251b051b32121505310 box21995_11_gram217_run0_eq (box21995_11_gram217_run32_eq)

def box21995_11_gram217 : Tree 12 := .close 55 0x746242b1769197819871b4719741b721b4609460813021307120321074ba71baa197a16480b361b260b2b762b73276919781b251b3217321a6b091b061b0b690b46021307120321097b8a087738598b380b37053a8b2a0b260b2b7327532713290b1b351b251b051b32121505310
private theorem box21995_11_gram217_checked : box21995_11_gram217.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram217_run (by decide +kernel)

private def box21995_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram216_right.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8a097a0877385a8b2a0b260b2b7327532813271329781b251b32191b0b690b46021307120321097b8738598b360b2b73275327132b351b251b051b32121505310))).map Grid.toRows)
private def box21995_11_gram218_run0 : Option (Grid 12) := box21995_11_gram218_run0Rows.map Grid.ofRows
private theorem box21995_11_gram218_run0_eq : (box21995_11_gram216_right.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8a097a0877385a8b2a0b260b2b7327532813271329781b251b32191b0b690b46021307120321097b8738598b360b2b73275327132b351b251b051b32121505310)) = box21995_11_gram218_run0 := by decide +kernel

private def box21995_11_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram218_run0.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8))).map Grid.toRows)
private def box21995_11_gram218_run32 : Option (Grid 12) := box21995_11_gram218_run32Rows.map Grid.ofRows
private theorem box21995_11_gram218_run32_eq : (box21995_11_gram218_run0.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8)) = box21995_11_gram218_run32 := by decide +kernel

private def box21995_11_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram218_run32.bind (run row21995Orientation.signs 5 0xa174a16461b274919781))).map Grid.toRows)
private def box21995_11_gram218_run64 : Option (Grid 12) := box21995_11_gram218_run64Rows.map Grid.ofRows
private theorem box21995_11_gram218_run64_eq : (box21995_11_gram218_run32.bind (run row21995Orientation.signs 5 0xa174a16461b274919781)) = box21995_11_gram218_run64 := by decide +kernel

private theorem box21995_11_gram218_run : box21995_11_gram216_right.bind (run row21995Orientation.signs 69 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8a097a0877385a8b2a0b260b2b7327532813271329781b251b32191b0b690b46021307120321097b8738598b360b2b73275327132b351b251b051b32121505310) = box21995_11_gram218_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8a097a0877385a8b2a0b260b2b7327532813271329781b251b32191b0b690b46021307120321097b8738598b360b2b73275327132b351b251b051b32121505310 box21995_11_gram218_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8 box21995_11_gram218_run32_eq (box21995_11_gram218_run64_eq))

def box21995_11_gram218 : Tree 12 := .close 69 0xa174a16461b2749197819871b2519741a6b0b690946021307120321074ba71baa197a097a164a06461b260b2b7329781b2519741b321a6b0b690b46094602130b7207120321074ba73b8a097a0877385a8b2a0b260b2b7327532813271329781b251b32191b0b690b46021307120321097b8738598b360b2b73275327132b351b251b051b32121505310
private theorem box21995_11_gram218_checked : box21995_11_gram218.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram216_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram218_run (by decide +kernel)

def box21995_11_gram216 : Tree 12 := .split 8 0xb69060b2b69060b2b69090b1b251b051 0 5 (170624980428228) box21995_11_gram217 box21995_11_gram218
private theorem box21995_11_gram216_checked : box21995_11_gram216.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram215_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram216_run box21995_11_gram216_left_eq box21995_11_gram216_right_eq box21995_11_gram217_checked box21995_11_gram218_checked

private def box21995_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram215_right.bind (run row21995Orientation.signs 32 0x74baa09797b87053b73273857532b46073857532b6909460738560b27532b690738560b27532b690a087738598b360b27532a0919781b32191b0b690b720b3109210a1b997b8738598b3b732753290b1a891b351b251b05191b0))).map Grid.toRows)
private def box21995_11_gram219_run0 : Option (Grid 12) := box21995_11_gram219_run0Rows.map Grid.ofRows
private theorem box21995_11_gram219_run0_eq : (box21995_11_gram215_right.bind (run row21995Orientation.signs 32 0x74baa09797b87053b73273857532b46073857532b6909460738560b27532b690738560b27532b690a087738598b360b27532a0919781b32191b0b690b720b3109210a1b997b8738598b3b732753290b1a891b351b251b05191b0)) = box21995_11_gram219_run0 := by decide +kernel

private def box21995_11_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram219_run0.bind (run row21995Orientation.signs 13 0x74baa09797b87053b73273857532b46073857532b69094607385))).map Grid.toRows)
private def box21995_11_gram219_run32 : Option (Grid 12) := box21995_11_gram219_run32Rows.map Grid.ofRows
private theorem box21995_11_gram219_run32_eq : (box21995_11_gram219_run0.bind (run row21995Orientation.signs 13 0x74baa09797b87053b73273857532b46073857532b69094607385)) = box21995_11_gram219_run32 := by decide +kernel

private theorem box21995_11_gram219_run : box21995_11_gram215_right.bind (run row21995Orientation.signs 45 0x74baa09797b87053b73273857532b46073857532b6909460738560b27532b690738560b27532b690a087738598b360b27532a0919781b32191b0b690b720b3109210a1b997b8738598b3b732753290b1a891b351b251b05191b0) = box21995_11_gram219_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x74baa09797b87053b73273857532b46073857532b6909460738560b27532b690738560b27532b690a087738598b360b27532a0919781b32191b0b690b720b3109210a1b997b8738598b3b732753290b1a891b351b251b05191b0 box21995_11_gram219_run0_eq (box21995_11_gram219_run32_eq)

private def box21995_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram219_run32 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram219_left : Option (Grid 12) := box21995_11_gram219_leftRows.map Grid.ofRows
private theorem box21995_11_gram219_left_eq : splitChild? row21995Orientation.signs box21995_11_gram219_run32 0 0 0 5 (170624980428228) false = box21995_11_gram219_left := by decide +kernel

private def box21995_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram219_run32 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram219_right : Option (Grid 12) := box21995_11_gram219_rightRows.map Grid.ofRows
private theorem box21995_11_gram219_right_eq : splitChild? row21995Orientation.signs box21995_11_gram219_run32 0 0 0 5 (170624980428228) true = box21995_11_gram219_right := by decide +kernel

private def box21995_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram219_left.bind (run row21995Orientation.signs 32 0xa1b661a4a674a174a164716461b2764242b17691b491749197819471b251a6b091b061b0b690b460946021307120321074ba97b8a197a097a06498b3815360b29742b732713292b142b190b1b351b251b051b321a6b021505310))).map Grid.toRows)
private def box21995_11_gram220_run0 : Option (Grid 12) := box21995_11_gram220_run0Rows.map Grid.ofRows
private theorem box21995_11_gram220_run0_eq : (box21995_11_gram219_left.bind (run row21995Orientation.signs 32 0xa1b661a4a674a174a164716461b2764242b17691b491749197819471b251a6b091b061b0b690b460946021307120321074ba97b8a197a097a06498b3815360b29742b732713292b142b190b1b351b251b051b321a6b021505310)) = box21995_11_gram220_run0 := by decide +kernel

private def box21995_11_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram220_run0.bind (run row21995Orientation.signs 13 0xa1b661a4a674a174a164716461b2764242b17691b49174919781))).map Grid.toRows)
private def box21995_11_gram220_run32 : Option (Grid 12) := box21995_11_gram220_run32Rows.map Grid.ofRows
private theorem box21995_11_gram220_run32_eq : (box21995_11_gram220_run0.bind (run row21995Orientation.signs 13 0xa1b661a4a674a174a164716461b2764242b17691b49174919781)) = box21995_11_gram220_run32 := by decide +kernel

private theorem box21995_11_gram220_run : box21995_11_gram219_left.bind (run row21995Orientation.signs 45 0xa1b661a4a674a174a164716461b2764242b17691b491749197819471b251a6b091b061b0b690b460946021307120321074ba97b8a197a097a06498b3815360b29742b732713292b142b190b1b351b251b051b321a6b021505310) = box21995_11_gram220_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa1b661a4a674a174a164716461b2764242b17691b491749197819471b251a6b091b061b0b690b460946021307120321074ba97b8a197a097a06498b3815360b29742b732713292b142b190b1b351b251b051b321a6b021505310 box21995_11_gram220_run0_eq (box21995_11_gram220_run32_eq)

def box21995_11_gram220 : Tree 12 := .close 45 0xa1b661a4a674a174a164716461b2764242b17691b491749197819471b251a6b091b061b0b690b460946021307120321074ba97b8a197a097a06498b3815360b29742b732713292b142b190b1b351b251b051b321a6b021505310
private theorem box21995_11_gram220_checked : box21995_11_gram220.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram219_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram220_run (by decide +kernel)

private def box21995_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram219_right.bind (run row21995Orientation.signs 32 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2b7328132b4917491409197819471b2519741b321a6b091b0b690b460946021307120321074ba97b8738598b3825360b2b73275327132b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram221_run0 : Option (Grid 12) := box21995_11_gram221_run0Rows.map Grid.ofRows
private theorem box21995_11_gram221_run0_eq : (box21995_11_gram219_right.bind (run row21995Orientation.signs 32 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2b7328132b4917491409197819471b2519741b321a6b091b0b690b460946021307120321074ba97b8738598b3825360b2b73275327132b351b251b05121505310)) = box21995_11_gram221_run0 := by decide +kernel

private def box21995_11_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram221_run0.bind (run row21995Orientation.signs 27 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2))).map Grid.toRows)
private def box21995_11_gram221_run32 : Option (Grid 12) := box21995_11_gram221_run32Rows.map Grid.ofRows
private theorem box21995_11_gram221_run32_eq : (box21995_11_gram221_run0.bind (run row21995Orientation.signs 27 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2)) = box21995_11_gram221_run32 := by decide +kernel

private theorem box21995_11_gram221_run : box21995_11_gram219_right.bind (run row21995Orientation.signs 59 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2b7328132b4917491409197819471b2519741b321a6b091b0b690b460946021307120321074ba97b8738598b3825360b2b73275327132b351b251b05121505310) = box21995_11_gram221_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2b7328132b4917491409197819471b2519741b321a6b091b0b690b460946021307120321074ba97b8738598b3825360b2b73275327132b351b251b05121505310 box21995_11_gram221_run0_eq (box21995_11_gram221_run32_eq)

def box21995_11_gram221 : Tree 12 := .close 59 0x9764764242b17491978198719471b2519741b4a0b460946021307120321074ba71ba97b8a197a097b7a47194a164a06498b361b260b2b7328132b4917491409197819471b2519741b321a6b091b0b690b460946021307120321074ba97b8738598b3825360b2b73275327132b351b251b05121505310
private theorem box21995_11_gram221_checked : box21995_11_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram219_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram221_run (by decide +kernel)

def box21995_11_gram219 : Tree 12 := .split 45 0x74baa09797b87053b73273857532b46073857532b6909460738560b27532b690738560b27532b690a087738598b360b27532a0919781b32191b0b690b720b3109210a1b997b8738598b3b732753290b1a891b351b251b05191b0 0 5 (170624980428228) box21995_11_gram220 box21995_11_gram221
private theorem box21995_11_gram219_checked : box21995_11_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram215_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram219_run box21995_11_gram219_left_eq box21995_11_gram219_right_eq box21995_11_gram220_checked box21995_11_gram221_checked

def box21995_11_gram215 : Tree 12 := .split 23 0x713221307120321082537053213032107385753221303210738575322130321073858053a0b2b251b05121505310 1 11 (120649808104178) box21995_11_gram216 box21995_11_gram219
private theorem box21995_11_gram215_checked : box21995_11_gram215.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram214_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram215_run box21995_11_gram215_left_eq box21995_11_gram215_right_eq box21995_11_gram216_checked box21995_11_gram219_checked

private def box21995_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram214_right.bind (run row21995Orientation.signs 4 0x7385325021505310))).map Grid.toRows)
private def box21995_11_gram222_run0 : Option (Grid 12) := box21995_11_gram222_run0Rows.map Grid.ofRows
private theorem box21995_11_gram222_run0_eq : (box21995_11_gram214_right.bind (run row21995Orientation.signs 4 0x7385325021505310)) = box21995_11_gram222_run0 := by decide +kernel

private theorem box21995_11_gram222_run : box21995_11_gram214_right.bind (run row21995Orientation.signs 4 0x7385325021505310) = box21995_11_gram222_run0 :=
  box21995_11_gram222_run0_eq

private def box21995_11_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram222_run0 0 0 1 11 (120649808104178) false).map Grid.toRows)
private def box21995_11_gram222_left : Option (Grid 12) := box21995_11_gram222_leftRows.map Grid.ofRows
private theorem box21995_11_gram222_left_eq : splitChild? row21995Orientation.signs box21995_11_gram222_run0 0 0 1 11 (120649808104178) false = box21995_11_gram222_left := by decide +kernel

private def box21995_11_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram222_run0 0 0 1 11 (120649808104178) true).map Grid.toRows)
private def box21995_11_gram222_right : Option (Grid 12) := box21995_11_gram222_rightRows.map Grid.ofRows
private theorem box21995_11_gram222_right_eq : splitChild? row21995Orientation.signs box21995_11_gram222_run0 0 0 1 11 (120649808104178) true = box21995_11_gram222_right := by decide +kernel

private def box21995_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram222_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_11_gram223_run0 : Option (Grid 12) := box21995_11_gram223_run0Rows.map Grid.ofRows
private theorem box21995_11_gram223_run0_eq : (box21995_11_gram222_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_11_gram223_run0 := by decide +kernel

private theorem box21995_11_gram223_run : box21995_11_gram222_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_11_gram223_run0 :=
  box21995_11_gram223_run0_eq

private def box21995_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram223_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram223_left : Option (Grid 12) := box21995_11_gram223_leftRows.map Grid.ofRows
private theorem box21995_11_gram223_left_eq : splitChild? row21995Orientation.signs box21995_11_gram223_run0 0 0 0 5 (181366732883508) false = box21995_11_gram223_left := by decide +kernel

private def box21995_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram223_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram223_right : Option (Grid 12) := box21995_11_gram223_rightRows.map Grid.ofRows
private theorem box21995_11_gram223_right_eq : splitChild? row21995Orientation.signs box21995_11_gram223_run0 0 0 0 5 (181366732883508) true = box21995_11_gram223_right := by decide +kernel

private def box21995_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram223_left.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab7327532b690b46097b8738560b2b73275327132b690a0877385a8b260b2753291b0b690b72071203210738598b38053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram224_run0 : Option (Grid 12) := box21995_11_gram224_run0Rows.map Grid.ofRows
private theorem box21995_11_gram224_run0_eq : (box21995_11_gram223_left.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab7327532b690b46097b8738560b2b73275327132b690a0877385a8b260b2753291b0b690b72071203210738598b38053a0b260b27032b351b251b051325021505310)) = box21995_11_gram224_run0 := by decide +kernel

private def box21995_11_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram224_run0.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab732))).map Grid.toRows)
private def box21995_11_gram224_run32 : Option (Grid 12) := box21995_11_gram224_run32Rows.map Grid.ofRows
private theorem box21995_11_gram224_run32_eq : (box21995_11_gram224_run0.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab732)) = box21995_11_gram224_run32 := by decide +kernel

private def box21995_11_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram224_run32.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741))).map Grid.toRows)
private def box21995_11_gram224_run64 : Option (Grid 12) := box21995_11_gram224_run64Rows.map Grid.ofRows
private theorem box21995_11_gram224_run64_eq : (box21995_11_gram224_run32.bind (run row21995Orientation.signs 32 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741)) = box21995_11_gram224_run64 := by decide +kernel

private def box21995_11_gram224_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram224_run64.bind (run row21995Orientation.signs 3 0xa174a1646172))).map Grid.toRows)
private def box21995_11_gram224_run96 : Option (Grid 12) := box21995_11_gram224_run96Rows.map Grid.ofRows
private theorem box21995_11_gram224_run96_eq : (box21995_11_gram224_run64.bind (run row21995Orientation.signs 3 0xa174a1646172)) = box21995_11_gram224_run96 := by decide +kernel

private theorem box21995_11_gram224_run : box21995_11_gram223_left.bind (run row21995Orientation.signs 99 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab7327532b690b46097b8738560b2b73275327132b690a0877385a8b260b2753291b0b690b72071203210738598b38053a0b260b27032b351b251b051325021505310) = box21995_11_gram224_run96 :=
  run_from_eq row21995Orientation.signs 32 67 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab7327532b690b46097b8738560b2b73275327132b690a0877385a8b260b2753291b0b690b72071203210738598b38053a0b260b27032b351b251b051325021505310 box21995_11_gram224_run0_eq (run_from_eq row21995Orientation.signs 32 35 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab732 box21995_11_gram224_run32_eq (run_from_eq row21995Orientation.signs 32 3 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741 box21995_11_gram224_run64_eq (box21995_11_gram224_run96_eq)))

def box21995_11_gram224 : Tree 12 := .close 99 0xa174a16461727462764242b176919781a6b0b4a074ba71baa197a097b7a461a4a164a0b1749197819741b721a6b0b4a074ba71baa197a09771a4a164b732a0b1749197819741a6b0b460946074ba71baa197a09773857194a164a06461b260b2b732753297819741a6b0b690b46074baa0977385719460b2978194719741b460946074bab7327532b690b46097b8738560b2b73275327132b690a0877385a8b260b2753291b0b690b72071203210738598b38053a0b260b27032b351b251b051325021505310
private theorem box21995_11_gram224_checked : box21995_11_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram223_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram224_run (by decide +kernel)

private def box21995_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram223_right.bind (run row21995Orientation.signs 27 0x7385b690b46060b2b69060b275327132b6907120321097b8738598b3908382538053a0b260b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram225_run0 : Option (Grid 12) := box21995_11_gram225_run0Rows.map Grid.ofRows
private theorem box21995_11_gram225_run0_eq : (box21995_11_gram223_right.bind (run row21995Orientation.signs 27 0x7385b690b46060b2b69060b275327132b6907120321097b8738598b3908382538053a0b260b2b7327032b351b251b051325021505310)) = box21995_11_gram225_run0 := by decide +kernel

private theorem box21995_11_gram225_run : box21995_11_gram223_right.bind (run row21995Orientation.signs 27 0x7385b690b46060b2b69060b275327132b6907120321097b8738598b3908382538053a0b260b2b7327032b351b251b051325021505310) = box21995_11_gram225_run0 :=
  box21995_11_gram225_run0_eq

private def box21995_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram225_run0 0 0 1 11 (117851165818911) false).map Grid.toRows)
private def box21995_11_gram225_left : Option (Grid 12) := box21995_11_gram225_leftRows.map Grid.ofRows
private theorem box21995_11_gram225_left_eq : splitChild? row21995Orientation.signs box21995_11_gram225_run0 0 0 1 11 (117851165818911) false = box21995_11_gram225_left := by decide +kernel

private def box21995_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram225_run0 0 0 1 11 (117851165818911) true).map Grid.toRows)
private def box21995_11_gram225_right : Option (Grid 12) := box21995_11_gram225_rightRows.map Grid.ofRows
private theorem box21995_11_gram225_right_eq : splitChild? row21995Orientation.signs box21995_11_gram225_run0 0 0 1 11 (117851165818911) true = box21995_11_gram225_right := by decide +kernel

private def box21995_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram225_left.bind (run row21995Orientation.signs 32 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba97b8a097a08771949283a8b260b2b73240b1974191b0b690b460946074ba97b8738585b360b2b732753240b1b690b460b720b310738585b360b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram226_run0 : Option (Grid 12) := box21995_11_gram226_run0Rows.map Grid.ofRows
private theorem box21995_11_gram226_run0_eq : (box21995_11_gram225_left.bind (run row21995Orientation.signs 32 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba97b8a097a08771949283a8b260b2b73240b1974191b0b690b460946074ba97b8738585b360b2b732753240b1b690b460b720b310738585b360b2b351b251b051)) = box21995_11_gram226_run0 := by decide +kernel

private def box21995_11_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram226_run0.bind (run row21995Orientation.signs 23 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba))).map Grid.toRows)
private def box21995_11_gram226_run32 : Option (Grid 12) := box21995_11_gram226_run32Rows.map Grid.ofRows
private theorem box21995_11_gram226_run32_eq : (box21995_11_gram226_run0.bind (run row21995Orientation.signs 23 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba)) = box21995_11_gram226_run32 := by decide +kernel

private theorem box21995_11_gram226_run : box21995_11_gram225_left.bind (run row21995Orientation.signs 55 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba97b8a097a08771949283a8b260b2b73240b1974191b0b690b460946074ba97b8738585b360b2b732753240b1b690b460b720b310738585b360b2b351b251b051) = box21995_11_gram226_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba97b8a097a08771949283a8b260b2b73240b1974191b0b690b460946074ba97b8738585b360b2b732753240b1b690b460b720b310738585b360b2b351b251b051 box21995_11_gram226_run0_eq (box21995_11_gram226_run32_eq)

def box21995_11_gram226 : Tree 12 := .close 55 0x7240742074ba70ba40baa0974296a0b4b7a4a06442b140b174919781b4719471b7419741a6b0b4a0b460946074ba97b8a097a08771949283a8b260b2b73240b1974191b0b690b460946074ba97b8738585b360b2b732753240b1b690b460b720b310738585b360b2b351b251b051
private theorem box21995_11_gram226_checked : box21995_11_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram225_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram226_run (by decide +kernel)

private def box21995_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram225_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385719498b385b380b39083a8b261b260b2b7327532a0919781974191b0b690b4609460b720b31074ba97b8a197738598b385b380b360b2b732b351b251b05191b0))).map Grid.toRows)
private def box21995_11_gram227_run0 : Option (Grid 12) := box21995_11_gram227_run0Rows.map Grid.ofRows
private theorem box21995_11_gram227_run0_eq : (box21995_11_gram225_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385719498b385b380b39083a8b261b260b2b7327532a0919781974191b0b690b4609460b720b31074ba97b8a197738598b385b380b360b2b732b351b251b05191b0)) = box21995_11_gram227_run0 := by decide +kernel

private def box21995_11_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram227_run0.bind (run row21995Orientation.signs 30 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385))).map Grid.toRows)
private def box21995_11_gram227_run32 : Option (Grid 12) := box21995_11_gram227_run32Rows.map Grid.ofRows
private theorem box21995_11_gram227_run32_eq : (box21995_11_gram227_run0.bind (run row21995Orientation.signs 30 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385)) = box21995_11_gram227_run32 := by decide +kernel

private theorem box21995_11_gram227_run : box21995_11_gram225_right.bind (run row21995Orientation.signs 62 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385719498b385b380b39083a8b261b260b2b7327532a0919781974191b0b690b4609460b720b31074ba97b8a197738598b385b380b360b2b732b351b251b05191b0) = box21995_11_gram227_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385719498b385b380b39083a8b261b260b2b7327532a0919781974191b0b690b4609460b720b31074ba97b8a197738598b385b380b360b2b732b351b251b05191b0 box21995_11_gram227_run0_eq (box21995_11_gram227_run32_eq)

def box21995_11_gram227 : Tree 12 := .close 62 0x71a4a174a16461b274919781a6b0946074ba71baa197a0977194a164a06460b2b73240b19741a6b091b0b690b4609460813074ba97b8a097a0877385719498b385b380b39083a8b261b260b2b7327532a0919781974191b0b690b4609460b720b31074ba97b8a197738598b385b380b360b2b732b351b251b05191b0
private theorem box21995_11_gram227_checked : box21995_11_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram225_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram227_run (by decide +kernel)

def box21995_11_gram225 : Tree 12 := .split 27 0x7385b690b46060b2b69060b275327132b6907120321097b8738598b3908382538053a0b260b2b7327032b351b251b051325021505310 1 11 (117851165818911) box21995_11_gram226 box21995_11_gram227
private theorem box21995_11_gram225_checked : box21995_11_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram223_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram225_run box21995_11_gram225_left_eq box21995_11_gram225_right_eq box21995_11_gram226_checked box21995_11_gram227_checked

def box21995_11_gram223 : Tree 12 := .split 2 0xb690b051 0 5 (181366732883508) box21995_11_gram224 box21995_11_gram225
private theorem box21995_11_gram223_checked : box21995_11_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram222_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram223_run box21995_11_gram223_left_eq box21995_11_gram223_right_eq box21995_11_gram224_checked box21995_11_gram225_checked

private def box21995_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram222_right.bind (run row21995Orientation.signs 10 0xb69060b2a1b9b253a0b291b0b690b310b251b051))).map Grid.toRows)
private def box21995_11_gram228_run0 : Option (Grid 12) := box21995_11_gram228_run0Rows.map Grid.ofRows
private theorem box21995_11_gram228_run0_eq : (box21995_11_gram222_right.bind (run row21995Orientation.signs 10 0xb69060b2a1b9b253a0b291b0b690b310b251b051)) = box21995_11_gram228_run0 := by decide +kernel

private theorem box21995_11_gram228_run : box21995_11_gram222_right.bind (run row21995Orientation.signs 10 0xb69060b2a1b9b253a0b291b0b690b310b251b051) = box21995_11_gram228_run0 :=
  box21995_11_gram228_run0_eq

private def box21995_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram228_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram228_left : Option (Grid 12) := box21995_11_gram228_leftRows.map Grid.ofRows
private theorem box21995_11_gram228_left_eq : splitChild? row21995Orientation.signs box21995_11_gram228_run0 0 0 0 5 (181366732883508) false = box21995_11_gram228_left := by decide +kernel

private def box21995_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram228_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram228_right : Option (Grid 12) := box21995_11_gram228_rightRows.map Grid.ofRows
private theorem box21995_11_gram228_right_eq : splitChild? row21995Orientation.signs box21995_11_gram228_run0 0 0 0 5 (181366732883508) true = box21995_11_gram228_right := by decide +kernel

private def box21995_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram228_left.bind (run row21995Orientation.signs 32 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8a09773859283825360b27052b732753271327032a091978191b0b6907120321097b8738598b360b2b732753271327032a0b190b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram229_run0 : Option (Grid 12) := box21995_11_gram229_run0Rows.map Grid.ofRows
private theorem box21995_11_gram229_run0_eq : (box21995_11_gram228_left.bind (run row21995Orientation.signs 32 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8a09773859283825360b27052b732753271327032a091978191b0b6907120321097b8738598b360b2b732753271327032a0b190b1b351b251b051325021505310)) = box21995_11_gram229_run0 := by decide +kernel

private def box21995_11_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram229_run0.bind (run row21995Orientation.signs 32 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8))).map Grid.toRows)
private def box21995_11_gram229_run32 : Option (Grid 12) := box21995_11_gram229_run32Rows.map Grid.ofRows
private theorem box21995_11_gram229_run32_eq : (box21995_11_gram229_run0.bind (run row21995Orientation.signs 32 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8)) = box21995_11_gram229_run32 := by decide +kernel

private def box21995_11_gram229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram229_run32.bind (run row21995Orientation.signs 13 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b0))).map Grid.toRows)
private def box21995_11_gram229_run64 : Option (Grid 12) := box21995_11_gram229_run64Rows.map Grid.ofRows
private theorem box21995_11_gram229_run64_eq : (box21995_11_gram229_run32.bind (run row21995Orientation.signs 13 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b0)) = box21995_11_gram229_run64 := by decide +kernel

private theorem box21995_11_gram229_run : box21995_11_gram228_left.bind (run row21995Orientation.signs 77 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8a09773859283825360b27052b732753271327032a091978191b0b6907120321097b8738598b360b2b732753271327032a0b190b1b351b251b051325021505310) = box21995_11_gram229_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8a09773859283825360b27052b732753271327032a091978191b0b6907120321097b8738598b360b2b732753271327032a0b190b1b351b251b051325021505310 box21995_11_gram229_run0_eq (run_from_eq row21995Orientation.signs 32 13 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8 box21995_11_gram229_run32_eq (box21995_11_gram229_run64_eq))

def box21995_11_gram229 : Tree 12 := .close 77 0xb076b7a4b6a476a4a6747462764242b17691749197819741a6b061b0b6a0b4a0b460a64074baa09742967194b732a0b1978194719741b690b460946074baa1977385a164a06461b260b2b732753271329781a6b0b690b46097b8a09773859283825360b27052b732753271327032a091978191b0b6907120321097b8738598b360b2b732753271327032a0b190b1b351b251b051325021505310
private theorem box21995_11_gram229_checked : box21995_11_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram229_run (by decide +kernel)

private def box21995_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram228_right.bind (run row21995Orientation.signs 32 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741b690b460946074ba97b860b2b73275327132b690b460738560b27532a09191b0b690b72071203210738598b390838053705360b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram230_run0 : Option (Grid 12) := box21995_11_gram230_run0Rows.map Grid.ofRows
private theorem box21995_11_gram230_run0_eq : (box21995_11_gram228_right.bind (run row21995Orientation.signs 32 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741b690b460946074ba97b860b2b73275327132b690b460738560b27532a09191b0b690b72071203210738598b390838053705360b27032b351b251b05121505310)) = box21995_11_gram230_run0 := by decide +kernel

private def box21995_11_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram230_run0.bind (run row21995Orientation.signs 32 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741))).map Grid.toRows)
private def box21995_11_gram230_run32 : Option (Grid 12) := box21995_11_gram230_run32Rows.map Grid.ofRows
private theorem box21995_11_gram230_run32_eq : (box21995_11_gram230_run0.bind (run row21995Orientation.signs 32 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741)) = box21995_11_gram230_run32 := by decide +kernel

private def box21995_11_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram230_run32.bind (run row21995Orientation.signs 11 0x21a7a27676a471a4a674a174a264a164764242b17491))).map Grid.toRows)
private def box21995_11_gram230_run64 : Option (Grid 12) := box21995_11_gram230_run64Rows.map Grid.ofRows
private theorem box21995_11_gram230_run64_eq : (box21995_11_gram230_run32.bind (run row21995Orientation.signs 11 0x21a7a27676a471a4a674a174a264a164764242b17491)) = box21995_11_gram230_run64 := by decide +kernel

private theorem box21995_11_gram230_run : box21995_11_gram228_right.bind (run row21995Orientation.signs 75 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741b690b460946074ba97b860b2b73275327132b690b460738560b27532a09191b0b690b72071203210738598b390838053705360b27032b351b251b05121505310) = box21995_11_gram230_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741b690b460946074ba97b860b2b73275327132b690b460738560b27532a09191b0b690b72071203210738598b390838053705360b27032b351b251b05121505310 box21995_11_gram230_run0_eq (run_from_eq row21995Orientation.signs 32 11 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741 box21995_11_gram230_run32_eq (box21995_11_gram230_run64_eq))

def box21995_11_gram230 : Tree 12 := .close 75 0x21a7a27676a471a4a674a174a264a164764242b1749197819741a6b0b4a0b460946074ba71baa197a097a0b4b7a4a164a06461b240b1749197819741a6b0b4a0b690b460946074baa097719460b27052978194719741b690b460946074ba97b860b2b73275327132b690b460738560b27532a09191b0b690b72071203210738598b390838053705360b27032b351b251b05121505310
private theorem box21995_11_gram230_checked : box21995_11_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram230_run (by decide +kernel)

def box21995_11_gram228 : Tree 12 := .split 10 0xb69060b2a1b9b253a0b291b0b690b310b251b051 0 5 (181366732883508) box21995_11_gram229 box21995_11_gram230
private theorem box21995_11_gram228_checked : box21995_11_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram222_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram228_run box21995_11_gram228_left_eq box21995_11_gram228_right_eq box21995_11_gram229_checked box21995_11_gram230_checked

def box21995_11_gram222 : Tree 12 := .split 4 0x7385325021505310 1 11 (120649808104178) box21995_11_gram223 box21995_11_gram228
private theorem box21995_11_gram222_checked : box21995_11_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram214_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram222_run box21995_11_gram222_left_eq box21995_11_gram222_right_eq box21995_11_gram223_checked box21995_11_gram228_checked

def box21995_11_gram214 : Tree 12 := .split 0 0x0 0 5 (175995856655868) box21995_11_gram215 box21995_11_gram222
theorem box21995_11_gram214_checked : box21995_11_gram214.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram213_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram214_run box21995_11_gram214_left_eq box21995_11_gram214_right_eq box21995_11_gram215_checked box21995_11_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
