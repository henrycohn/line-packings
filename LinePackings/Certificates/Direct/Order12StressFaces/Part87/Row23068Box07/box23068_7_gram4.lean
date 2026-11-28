module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07.Bounds

/-! # Gram checks for row 23068 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b460b05176907120))).map Grid.toRows)
private def box23068_7_gram4_run0 : Option (Grid 12) := box23068_7_gram4_run0Rows.map Grid.ofRows
private theorem box23068_7_gram4_run0_eq : (box23068_7_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b460b05176907120)) = box23068_7_gram4_run0 := by decide +kernel

private theorem box23068_7_gram4_run : box23068_7_gram3_left.bind (run row23068Orientation.signs 6 0x54b1b941b460b05176907120) = box23068_7_gram4_run0 :=
  box23068_7_gram4_run0_eq

private def box23068_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram4_run0 0 0 0 5 (185233882367343) false).map Grid.toRows)
private def box23068_7_gram4_left : Option (Grid 12) := box23068_7_gram4_leftRows.map Grid.ofRows
private theorem box23068_7_gram4_left_eq : splitChild? row23068Orientation.signs box23068_7_gram4_run0 0 0 0 5 (185233882367343) false = box23068_7_gram4_left := by decide +kernel

private def box23068_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram4_run0 0 0 0 5 (185233882367343) true).map Grid.toRows)
private def box23068_7_gram4_right : Option (Grid 12) := box23068_7_gram4_rightRows.map Grid.ofRows
private theorem box23068_7_gram4_right_eq : splitChild? row23068Orientation.signs box23068_7_gram4_run0 0 0 0 5 (185233882367343) true = box23068_7_gram4_right := by decide +kernel

private def box23068_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram4_left.bind (run row23068Orientation.signs 9 0x615270324390657076403210425140512150))).map Grid.toRows)
private def box23068_7_gram5_run0 : Option (Grid 12) := box23068_7_gram5_run0Rows.map Grid.ofRows
private theorem box23068_7_gram5_run0_eq : (box23068_7_gram4_left.bind (run row23068Orientation.signs 9 0x615270324390657076403210425140512150)) = box23068_7_gram5_run0 := by decide +kernel

private theorem box23068_7_gram5_run : box23068_7_gram4_left.bind (run row23068Orientation.signs 9 0x615270324390657076403210425140512150) = box23068_7_gram5_run0 :=
  box23068_7_gram5_run0_eq

private def box23068_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram5_run0 0 0 1 11 (36256012742785) false).map Grid.toRows)
private def box23068_7_gram5_left : Option (Grid 12) := box23068_7_gram5_leftRows.map Grid.ofRows
private theorem box23068_7_gram5_left_eq : splitChild? row23068Orientation.signs box23068_7_gram5_run0 0 0 1 11 (36256012742785) false = box23068_7_gram5_left := by decide +kernel

private def box23068_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram5_run0 0 0 1 11 (36256012742785) true).map Grid.toRows)
private def box23068_7_gram5_right : Option (Grid 12) := box23068_7_gram5_rightRows.map Grid.ofRows
private theorem box23068_7_gram5_right_eq : splitChild? row23068Orientation.signs box23068_7_gram5_run0 0 0 1 11 (36256012742785) true = box23068_7_gram5_right := by decide +kernel

private def box23068_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram5_left.bind (run row23068Orientation.signs 18 0xa18465b19541435084306193635284b154b180b191b061b0b960b460b052b451b251b051))).map Grid.toRows)
private def box23068_7_gram6_run0 : Option (Grid 12) := box23068_7_gram6_run0Rows.map Grid.ofRows
private theorem box23068_7_gram6_run0_eq : (box23068_7_gram5_left.bind (run row23068Orientation.signs 18 0xa18465b19541435084306193635284b154b180b191b061b0b960b460b052b451b251b051)) = box23068_7_gram6_run0 := by decide +kernel

private theorem box23068_7_gram6_run : box23068_7_gram5_left.bind (run row23068Orientation.signs 18 0xa18465b19541435084306193635284b154b180b191b061b0b960b460b052b451b251b051) = box23068_7_gram6_run0 :=
  box23068_7_gram6_run0_eq

private def box23068_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram6_run0 0 0 0 5 (174479138354026) false).map Grid.toRows)
private def box23068_7_gram6_left : Option (Grid 12) := box23068_7_gram6_leftRows.map Grid.ofRows
private theorem box23068_7_gram6_left_eq : splitChild? row23068Orientation.signs box23068_7_gram6_run0 0 0 0 5 (174479138354026) false = box23068_7_gram6_left := by decide +kernel

private def box23068_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram6_run0 0 0 0 5 (174479138354026) true).map Grid.toRows)
private def box23068_7_gram6_right : Option (Grid 12) := box23068_7_gram6_rightRows.map Grid.ofRows
private theorem box23068_7_gram6_right_eq : splitChild? row23068Orientation.signs box23068_7_gram6_run0 0 0 0 5 (174479138354026) true = box23068_7_gram6_right := by decide +kernel

private def box23068_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram6_left.bind (run row23068Orientation.signs 32 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b352635260527532743286b195b165b1b981b2514251ba4195319231423191b061b0b960b4602130321098b365936193b3526352b0526052b251405165703250215095305310))).map Grid.toRows)
private def box23068_7_gram7_run0 : Option (Grid 12) := box23068_7_gram7_run0Rows.map Grid.ofRows
private theorem box23068_7_gram7_run0_eq : (box23068_7_gram6_left.bind (run row23068Orientation.signs 32 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b352635260527532743286b195b165b1b981b2514251ba4195319231423191b061b0b960b4602130321098b365936193b3526352b0526052b251405165703250215095305310)) = box23068_7_gram7_run0 := by decide +kernel

private def box23068_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram7_run0.bind (run row23068Orientation.signs 28 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b35263526052))).map Grid.toRows)
private def box23068_7_gram7_run32 : Option (Grid 12) := box23068_7_gram7_run32Rows.map Grid.ofRows
private theorem box23068_7_gram7_run32_eq : (box23068_7_gram7_run0.bind (run row23068Orientation.signs 28 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b35263526052)) = box23068_7_gram7_run32 := by decide +kernel

private theorem box23068_7_gram7_run : box23068_7_gram6_left.bind (run row23068Orientation.signs 60 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b352635260527532743286b195b165b1b981b2514251ba4195319231423191b061b0b960b4602130321098b365936193b3526352b0526052b251405165703250215095305310) = box23068_7_gram7_run32 :=
  run_from_eq row23068Orientation.signs 32 28 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b352635260527532743286b195b165b1b981b2514251ba4195319231423191b061b0b960b4602130321098b365936193b3526352b0526052b251405165703250215095305310 box23068_7_gram7_run0_eq (box23068_7_gram7_run32_eq)

def box23068_7_gram7 : Tree 12 := .close 60 0x82a442a38293a273843298b182b1846192314231432161b064904390b96021303210a3b8429798b692b6b2967395b0956193b352635260527532743286b195b165b1b981b2514251ba4195319231423191b061b0b960b4602130321098b365936193b3526352b0526052b251405165703250215095305310
private theorem box23068_7_gram7_checked : box23068_7_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram7_run (by decide +kernel)

private def box23068_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram6_right.bind (run row23068Orientation.signs 25 0x98b1b96098b3b352605265b161b0b3103210b0956593619395439143635260524351b0519531659043503250215095305310))).map Grid.toRows)
private def box23068_7_gram8_run0 : Option (Grid 12) := box23068_7_gram8_run0Rows.map Grid.ofRows
private theorem box23068_7_gram8_run0_eq : (box23068_7_gram6_right.bind (run row23068Orientation.signs 25 0x98b1b96098b3b352605265b161b0b3103210b0956593619395439143635260524351b0519531659043503250215095305310)) = box23068_7_gram8_run0 := by decide +kernel

private theorem box23068_7_gram8_run : box23068_7_gram6_right.bind (run row23068Orientation.signs 25 0x98b1b96098b3b352605265b161b0b3103210b0956593619395439143635260524351b0519531659043503250215095305310) = box23068_7_gram8_run0 :=
  box23068_7_gram8_run0_eq

def box23068_7_gram8 : Tree 12 := .close 25 0x98b1b96098b3b352605265b161b0b3103210b0956593619395439143635260524351b0519531659043503250215095305310
private theorem box23068_7_gram8_checked : box23068_7_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram8_run (by decide +kernel)

def box23068_7_gram6 : Tree 12 := .split 18 0xa18465b19541435084306193635284b154b180b191b061b0b960b460b052b451b251b051 0 5 (174479138354026) box23068_7_gram7 box23068_7_gram8
private theorem box23068_7_gram6_checked : box23068_7_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram6_run box23068_7_gram6_left_eq box23068_7_gram6_right_eq box23068_7_gram7_checked box23068_7_gram8_checked

private def box23068_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram5_right.bind (run row23068Orientation.signs 5 0x86b154b161b0b460b051))).map Grid.toRows)
private def box23068_7_gram9_run0 : Option (Grid 12) := box23068_7_gram9_run0Rows.map Grid.ofRows
private theorem box23068_7_gram9_run0_eq : (box23068_7_gram5_right.bind (run row23068Orientation.signs 5 0x86b154b161b0b460b051)) = box23068_7_gram9_run0 := by decide +kernel

private theorem box23068_7_gram9_run : box23068_7_gram5_right.bind (run row23068Orientation.signs 5 0x86b154b161b0b460b051) = box23068_7_gram9_run0 :=
  box23068_7_gram9_run0_eq

private def box23068_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram9_run0 0 0 0 5 (174479138354026) false).map Grid.toRows)
private def box23068_7_gram9_left : Option (Grid 12) := box23068_7_gram9_leftRows.map Grid.ofRows
private theorem box23068_7_gram9_left_eq : splitChild? row23068Orientation.signs box23068_7_gram9_run0 0 0 0 5 (174479138354026) false = box23068_7_gram9_left := by decide +kernel

private def box23068_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram9_run0 0 0 0 5 (174479138354026) true).map Grid.toRows)
private def box23068_7_gram9_right : Option (Grid 12) := box23068_7_gram9_rightRows.map Grid.ofRows
private theorem box23068_7_gram9_right_eq : splitChild? row23068Orientation.signs box23068_7_gram9_run0 0 0 0 5 (174479138354026) true = box23068_7_gram9_right := by decide +kernel

private def box23068_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram9_left.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b36193b762b35263526052713286b184b154b1b251923165b091b061b04390b960b4607460435076408430213032106052703280b1b05140516570325021505310))).map Grid.toRows)
private def box23068_7_gram10_run0 : Option (Grid 12) := box23068_7_gram10_run0Rows.map Grid.ofRows
private theorem box23068_7_gram10_run0_eq : (box23068_7_gram9_left.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b36193b762b35263526052713286b184b154b1b251923165b091b061b04390b960b4607460435076408430213032106052703280b1b05140516570325021505310)) = box23068_7_gram10_run0 := by decide +kernel

private def box23068_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram10_run0.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b3))).map Grid.toRows)
private def box23068_7_gram10_run32 : Option (Grid 12) := box23068_7_gram10_run32Rows.map Grid.ofRows
private theorem box23068_7_gram10_run32_eq : (box23068_7_gram10_run0.bind (run row23068Orientation.signs 32 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b3)) = box23068_7_gram10_run32 := by decide +kernel

private def box23068_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram10_run32.bind (run row23068Orientation.signs 22 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba712130))).map Grid.toRows)
private def box23068_7_gram10_run64 : Option (Grid 12) := box23068_7_gram10_run64Rows.map Grid.ofRows
private theorem box23068_7_gram10_run64_eq : (box23068_7_gram10_run32.bind (run row23068Orientation.signs 22 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba712130)) = box23068_7_gram10_run64 := by decide +kernel

private theorem box23068_7_gram10_run : box23068_7_gram9_left.bind (run row23068Orientation.signs 86 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b36193b762b35263526052713286b184b154b1b251923165b091b061b04390b960b4607460435076408430213032106052703280b1b05140516570325021505310) = box23068_7_gram10_run64 :=
  run_from_eq row23068Orientation.signs 32 54 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b36193b762b35263526052713286b184b154b1b251923165b091b061b04390b960b4607460435076408430213032106052703280b1b05140516570325021505310 box23068_7_gram10_run0_eq (run_from_eq row23068Orientation.signs 32 22 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b3 box23068_7_gram10_run32_eq (box23068_7_gram10_run64_eq))

def box23068_7_gram10 : Tree 12 := .close 86 0x21a4a194a97442a3a273a24343a2a3427432a13242314321a9b8a3b8429792b6a273743298b1b981ba7121303210a3b87194a18498b34273b762b35274327132b981ba718461b751b3514351b25192314231432191b061b06490b960764084302130321042977194a18498b36193b762b35263526052713286b184b154b1b251923165b091b061b04390b960b4607460435076408430213032106052703280b1b05140516570325021505310
private theorem box23068_7_gram10_checked : box23068_7_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram10_run (by decide +kernel)

private def box23068_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram9_right.bind (run row23068Orientation.signs 32 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253b352635275327132703286b154b18461b35195419531923191b061b0b960b460746076408430b3103210b762703280b1b251b051423165b03250215095305310))).map Grid.toRows)
private def box23068_7_gram11_run0 : Option (Grid 12) := box23068_7_gram11_run0Rows.map Grid.ofRows
private theorem box23068_7_gram11_run0_eq : (box23068_7_gram9_right.bind (run row23068Orientation.signs 32 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253b352635275327132703286b154b18461b35195419531923191b061b0b960b460746076408430b3103210b762703280b1b251b051423165b03250215095305310)) = box23068_7_gram11_run0 := by decide +kernel

private def box23068_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram11_run0.bind (run row23068Orientation.signs 32 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253))).map Grid.toRows)
private def box23068_7_gram11_run32 : Option (Grid 12) := box23068_7_gram11_run32Rows.map Grid.ofRows
private theorem box23068_7_gram11_run32_eq : (box23068_7_gram11_run0.bind (run row23068Orientation.signs 32 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253)) = box23068_7_gram11_run32 := by decide +kernel

private def box23068_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram11_run32.bind (run row23068Orientation.signs 24 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba71405195415431))).map Grid.toRows)
private def box23068_7_gram11_run64 : Option (Grid 12) := box23068_7_gram11_run64Rows.map Grid.ofRows
private theorem box23068_7_gram11_run64_eq : (box23068_7_gram11_run32.bind (run row23068Orientation.signs 24 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba71405195415431)) = box23068_7_gram11_run64 := by decide +kernel

private theorem box23068_7_gram11_run : box23068_7_gram9_right.bind (run row23068Orientation.signs 88 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253b352635275327132703286b154b18461b35195419531923191b061b0b960b460746076408430b3103210b762703280b1b251b051423165b03250215095305310) = box23068_7_gram11_run64 :=
  run_from_eq row23068Orientation.signs 32 56 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253b352635275327132703286b154b18461b35195419531923191b061b0b960b460746076408430b3103210b762703280b1b251b051423165b03250215095305310 box23068_7_gram11_run0_eq (run_from_eq row23068Orientation.signs 32 24 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253 box23068_7_gram11_run32_eq (box23068_7_gram11_run64_eq))

def box23068_7_gram11 : Tree 12 := .close 88 0x21a4a19442a3a273a953a243a532a1324351543142314390a9b8a3b87395a2734273753298b154b1ba7140519541543191b0b960b460a3b8b79573957194a1846052753274327132b981ba718461b7514351a54195414321b760435076404297739571947094a18498b3659361939253b352635275327132703286b154b18461b35195419531923191b061b0b960b460746076408430b3103210b762703280b1b251b051423165b03250215095305310
private theorem box23068_7_gram11_checked : box23068_7_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram11_run (by decide +kernel)

def box23068_7_gram9 : Tree 12 := .split 5 0x86b154b161b0b460b051 0 5 (174479138354026) box23068_7_gram10 box23068_7_gram11
private theorem box23068_7_gram9_checked : box23068_7_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram9_run box23068_7_gram9_left_eq box23068_7_gram9_right_eq box23068_7_gram10_checked box23068_7_gram11_checked

def box23068_7_gram5 : Tree 12 := .split 9 0x615270324390657076403210425140512150 1 11 (36256012742785) box23068_7_gram6 box23068_7_gram9
private theorem box23068_7_gram5_checked : box23068_7_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram5_run box23068_7_gram5_left_eq box23068_7_gram5_right_eq box23068_7_gram6_checked box23068_7_gram9_checked

private def box23068_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram4_right.bind (run row23068Orientation.signs 7 0x7032321021537150215095305310))).map Grid.toRows)
private def box23068_7_gram12_run0 : Option (Grid 12) := box23068_7_gram12_run0Rows.map Grid.ofRows
private theorem box23068_7_gram12_run0_eq : (box23068_7_gram4_right.bind (run row23068Orientation.signs 7 0x7032321021537150215095305310)) = box23068_7_gram12_run0 := by decide +kernel

private theorem box23068_7_gram12_run : box23068_7_gram4_right.bind (run row23068Orientation.signs 7 0x7032321021537150215095305310) = box23068_7_gram12_run0 :=
  box23068_7_gram12_run0_eq

private def box23068_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram12_run0 0 0 1 11 (36256012742785) false).map Grid.toRows)
private def box23068_7_gram12_left : Option (Grid 12) := box23068_7_gram12_leftRows.map Grid.ofRows
private theorem box23068_7_gram12_left_eq : splitChild? row23068Orientation.signs box23068_7_gram12_run0 0 0 1 11 (36256012742785) false = box23068_7_gram12_left := by decide +kernel

private def box23068_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram12_run0 0 0 1 11 (36256012742785) true).map Grid.toRows)
private def box23068_7_gram12_right : Option (Grid 12) := box23068_7_gram12_rightRows.map Grid.ofRows
private theorem box23068_7_gram12_right_eq : splitChild? row23068Orientation.signs box23068_7_gram12_run0 0 0 1 11 (36256012742785) true = box23068_7_gram12_right := by decide +kernel

private def box23068_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram12_left.bind (run row23068Orientation.signs 32 0x40977094409374539043753290b143514051543143214390b960b095425395b154b190b14391405191b0b960b46042b5b09595b154b190b1953191b0b960b460b052b251b051))).map Grid.toRows)
private def box23068_7_gram13_run0 : Option (Grid 12) := box23068_7_gram13_run0Rows.map Grid.ofRows
private theorem box23068_7_gram13_run0_eq : (box23068_7_gram12_left.bind (run row23068Orientation.signs 32 0x40977094409374539043753290b143514051543143214390b960b095425395b154b190b14391405191b0b960b46042b5b09595b154b190b1953191b0b960b460b052b251b051)) = box23068_7_gram13_run0 := by decide +kernel

private def box23068_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram13_run0.bind (run row23068Orientation.signs 3 0x409770944093))).map Grid.toRows)
private def box23068_7_gram13_run32 : Option (Grid 12) := box23068_7_gram13_run32Rows.map Grid.ofRows
private theorem box23068_7_gram13_run32_eq : (box23068_7_gram13_run0.bind (run row23068Orientation.signs 3 0x409770944093)) = box23068_7_gram13_run32 := by decide +kernel

private theorem box23068_7_gram13_run : box23068_7_gram12_left.bind (run row23068Orientation.signs 35 0x40977094409374539043753290b143514051543143214390b960b095425395b154b190b14391405191b0b960b46042b5b09595b154b190b1953191b0b960b460b052b251b051) = box23068_7_gram13_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0x40977094409374539043753290b143514051543143214390b960b095425395b154b190b14391405191b0b960b46042b5b09595b154b190b1953191b0b960b460b052b251b051 box23068_7_gram13_run0_eq (box23068_7_gram13_run32_eq)

def box23068_7_gram13 : Tree 12 := .close 35 0x40977094409374539043753290b143514051543143214390b960b095425395b154b190b14391405191b0b960b46042b5b09595b154b190b1953191b0b960b460b052b251b051
private theorem box23068_7_gram13_checked : box23068_7_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram13_run (by decide +kernel)

private def box23068_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram12_right.bind (run row23068Orientation.signs 22 0x6593764354b14351405154314390b4606340405154314351954154b14391953191b0b960b460b31085b1b051))).map Grid.toRows)
private def box23068_7_gram14_run0 : Option (Grid 12) := box23068_7_gram14_run0Rows.map Grid.ofRows
private theorem box23068_7_gram14_run0_eq : (box23068_7_gram12_right.bind (run row23068Orientation.signs 22 0x6593764354b14351405154314390b4606340405154314351954154b14391953191b0b960b460b31085b1b051)) = box23068_7_gram14_run0 := by decide +kernel

private theorem box23068_7_gram14_run : box23068_7_gram12_right.bind (run row23068Orientation.signs 22 0x6593764354b14351405154314390b4606340405154314351954154b14391953191b0b960b460b31085b1b051) = box23068_7_gram14_run0 :=
  box23068_7_gram14_run0_eq

private def box23068_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram14_run0 0 0 0 5 (195988626380659) false).map Grid.toRows)
private def box23068_7_gram14_left : Option (Grid 12) := box23068_7_gram14_leftRows.map Grid.ofRows
private theorem box23068_7_gram14_left_eq : splitChild? row23068Orientation.signs box23068_7_gram14_run0 0 0 0 5 (195988626380659) false = box23068_7_gram14_left := by decide +kernel

private def box23068_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram14_run0 0 0 0 5 (195988626380659) true).map Grid.toRows)
private def box23068_7_gram14_right : Option (Grid 12) := box23068_7_gram14_rightRows.map Grid.ofRows
private theorem box23068_7_gram14_right_eq : splitChild? row23068Orientation.signs box23068_7_gram14_run0 0 0 0 5 (195988626380659) true = box23068_7_gram14_right := by decide +kernel

private def box23068_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram14_left.bind (run row23068Orientation.signs 32 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b154b1b981435140516541543161b04390b760b46076403210739598b3659361938753b762b35263527532b351b251b05140519541953154313250215063405310))).map Grid.toRows)
private def box23068_7_gram15_run0 : Option (Grid 12) := box23068_7_gram15_run0Rows.map Grid.ofRows
private theorem box23068_7_gram15_run0_eq : (box23068_7_gram14_left.bind (run row23068Orientation.signs 32 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b154b1b981435140516541543161b04390b760b46076403210739598b3659361938753b762b35263527532b351b251b05140519541953154313250215063405310)) = box23068_7_gram15_run0 := by decide +kernel

private def box23068_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram15_run0.bind (run row23068Orientation.signs 32 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b1))).map Grid.toRows)
private def box23068_7_gram15_run32 : Option (Grid 12) := box23068_7_gram15_run32Rows.map Grid.ofRows
private theorem box23068_7_gram15_run32_eq : (box23068_7_gram15_run0.bind (run row23068Orientation.signs 32 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b1)) = box23068_7_gram15_run32 := by decide +kernel

private def box23068_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram15_run32.bind (run row23068Orientation.signs 8 0x947171b07490b74091b874a884a7b795))).map Grid.toRows)
private def box23068_7_gram15_run64 : Option (Grid 12) := box23068_7_gram15_run64Rows.map Grid.ofRows
private theorem box23068_7_gram15_run64_eq : (box23068_7_gram15_run32.bind (run row23068Orientation.signs 8 0x947171b07490b74091b874a884a7b795)) = box23068_7_gram15_run64 := by decide +kernel

private theorem box23068_7_gram15_run : box23068_7_gram14_left.bind (run row23068Orientation.signs 72 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b154b1b981435140516541543161b04390b760b46076403210739598b3659361938753b762b35263527532b351b251b05140519541953154313250215063405310) = box23068_7_gram15_run64 :=
  run_from_eq row23068Orientation.signs 32 40 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b154b1b981435140516541543161b04390b760b46076403210739598b3659361938753b762b35263527532b351b251b05140519541953154313250215063405310 box23068_7_gram15_run0_eq (run_from_eq row23068Orientation.signs 32 8 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b1 box23068_7_gram15_run32_eq (box23068_7_gram15_run64_eq))

def box23068_7_gram15 : Tree 12 := .close 72 0x947171b07490b74091b874a884a7b795879587a47194b0937453753298b184b154b170b1b981b371b751b45143514051543173214390b960b46085b984a7b795879571947453605275327132703298b154b1b981435140516541543161b04390b760b46076403210739598b3659361938753b762b35263527532b351b251b05140519541953154313250215063405310
private theorem box23068_7_gram15_checked : box23068_7_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box23068_7_gram15_run (by decide +kernel)

private def box23068_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram14_right.bind (run row23068Orientation.signs 32 0x41a7a187879587a47194a174859374537153753298b184b154b13271b4514351543173214390b960b46084307194a18498b37453215375327132b3514351b051405195315431325021505310))).map Grid.toRows)
private def box23068_7_gram16_run0 : Option (Grid 12) := box23068_7_gram16_run0Rows.map Grid.ofRows
private theorem box23068_7_gram16_run0_eq : (box23068_7_gram14_right.bind (run row23068Orientation.signs 32 0x41a7a187879587a47194a174859374537153753298b184b154b13271b4514351543173214390b960b46084307194a18498b37453215375327132b3514351b051405195315431325021505310)) = box23068_7_gram16_run0 := by decide +kernel

private def box23068_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram16_run0.bind (run row23068Orientation.signs 6 0x41a7a187879587a47194a174))).map Grid.toRows)
private def box23068_7_gram16_run32 : Option (Grid 12) := box23068_7_gram16_run32Rows.map Grid.ofRows
private theorem box23068_7_gram16_run32_eq : (box23068_7_gram16_run0.bind (run row23068Orientation.signs 6 0x41a7a187879587a47194a174)) = box23068_7_gram16_run32 := by decide +kernel

private theorem box23068_7_gram16_run : box23068_7_gram14_right.bind (run row23068Orientation.signs 38 0x41a7a187879587a47194a174859374537153753298b184b154b13271b4514351543173214390b960b46084307194a18498b37453215375327132b3514351b051405195315431325021505310) = box23068_7_gram16_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x41a7a187879587a47194a174859374537153753298b184b154b13271b4514351543173214390b960b46084307194a18498b37453215375327132b3514351b051405195315431325021505310 box23068_7_gram16_run0_eq (box23068_7_gram16_run32_eq)

def box23068_7_gram16 : Tree 12 := .close 38 0x41a7a187879587a47194a174859374537153753298b184b154b13271b4514351543173214390b960b46084307194a18498b37453215375327132b3514351b051405195315431325021505310
private theorem box23068_7_gram16_checked : box23068_7_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box23068_7_gram16_run (by decide +kernel)

def box23068_7_gram14 : Tree 12 := .split 22 0x6593764354b14351405154314390b4606340405154314351954154b14391953191b0b960b460b31085b1b051 0 5 (195988626380659) box23068_7_gram15 box23068_7_gram16
private theorem box23068_7_gram14_checked : box23068_7_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram14_run box23068_7_gram14_left_eq box23068_7_gram14_right_eq box23068_7_gram15_checked box23068_7_gram16_checked

def box23068_7_gram12 : Tree 12 := .split 7 0x7032321021537150215095305310 1 11 (36256012742785) box23068_7_gram13 box23068_7_gram14
private theorem box23068_7_gram12_checked : box23068_7_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_7_gram12_run box23068_7_gram12_left_eq box23068_7_gram12_right_eq box23068_7_gram13_checked box23068_7_gram14_checked

def box23068_7_gram4 : Tree 12 := .split 6 0x54b1b941b460b05176907120 0 5 (185233882367343) box23068_7_gram5 box23068_7_gram12
theorem box23068_7_gram4_checked : box23068_7_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_7_gram4_run box23068_7_gram4_left_eq box23068_7_gram4_right_eq box23068_7_gram5_checked box23068_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
