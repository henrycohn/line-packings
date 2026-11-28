module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram3_left.bind (run row21109Orientation.signs 10 0x6543634060526543634060526543634060526543))).map Grid.toRows)
private def box21109_9_gram4_run0 : Option (Grid 12) := box21109_9_gram4_run0Rows.map Grid.ofRows
private theorem box21109_9_gram4_run0_eq : (box21109_9_gram3_left.bind (run row21109Orientation.signs 10 0x6543634060526543634060526543634060526543)) = box21109_9_gram4_run0 := by decide +kernel

private theorem box21109_9_gram4_run : box21109_9_gram3_left.bind (run row21109Orientation.signs 10 0x6543634060526543634060526543634060526543) = box21109_9_gram4_run0 :=
  box21109_9_gram4_run0_eq

private def box21109_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram4_run0 0 0 0 7 (159430516701293) false).map Grid.toRows)
private def box21109_9_gram4_left : Option (Grid 12) := box21109_9_gram4_leftRows.map Grid.ofRows
private theorem box21109_9_gram4_left_eq : splitChild? row21109Orientation.signs box21109_9_gram4_run0 0 0 0 7 (159430516701293) false = box21109_9_gram4_left := by decide +kernel

private def box21109_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram4_run0 0 0 0 7 (159430516701293) true).map Grid.toRows)
private def box21109_9_gram4_right : Option (Grid 12) := box21109_9_gram4_rightRows.map Grid.ofRows
private theorem box21109_9_gram4_right_eq : splitChild? row21109Orientation.signs box21109_9_gram4_run0 0 0 0 7 (159430516701293) true = box21109_9_gram4_right := by decide +kernel

private def box21109_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram4_left.bind (run row21109Orientation.signs 32 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490b3a5a054b5736543a4906340614090b7b3a5a054b083b5736052a49090b7b3a5a054b083b57365439041634091b7b187b087b375b175b5736052735175207120))).map Grid.toRows)
private def box21109_9_gram5_run0 : Option (Grid 12) := box21109_9_gram5_run0Rows.map Grid.ofRows
private theorem box21109_9_gram5_run0_eq : (box21109_9_gram4_left.bind (run row21109Orientation.signs 32 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490b3a5a054b5736543a4906340614090b7b3a5a054b083b5736052a49090b7b3a5a054b083b57365439041634091b7b187b087b375b175b5736052735175207120)) = box21109_9_gram5_run0 := by decide +kernel

private def box21109_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram5_run0.bind (run row21109Orientation.signs 17 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490))).map Grid.toRows)
private def box21109_9_gram5_run32 : Option (Grid 12) := box21109_9_gram5_run32Rows.map Grid.ofRows
private theorem box21109_9_gram5_run32_eq : (box21109_9_gram5_run0.bind (run row21109Orientation.signs 17 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490)) = box21109_9_gram5_run32 := by decide +kernel

private theorem box21109_9_gram5_run : box21109_9_gram4_left.bind (run row21109Orientation.signs 49 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490b3a5a054b5736543a4906340614090b7b3a5a054b083b5736052a49090b7b3a5a054b083b57365439041634091b7b187b087b375b175b5736052735175207120) = box21109_9_gram5_run32 :=
  run_from_eq row21109Orientation.signs 32 17 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490b3a5a054b5736543a4906340614090b7b3a5a054b083b5736052a49090b7b3a5a054b083b57365439041634091b7b187b087b375b175b5736052735175207120 box21109_9_gram5_run0_eq (box21109_9_gram5_run32_eq)

private def box21109_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram5_run32 0 0 1 2 (70784755447350) false).map Grid.toRows)
private def box21109_9_gram5_left : Option (Grid 12) := box21109_9_gram5_leftRows.map Grid.ofRows
private theorem box21109_9_gram5_left_eq : splitChild? row21109Orientation.signs box21109_9_gram5_run32 0 0 1 2 (70784755447350) false = box21109_9_gram5_left := by decide +kernel

private def box21109_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram5_run32 0 0 1 2 (70784755447350) true).map Grid.toRows)
private def box21109_9_gram5_right : Option (Grid 12) := box21109_9_gram5_rightRows.map Grid.ofRows
private theorem box21109_9_gram5_right_eq : splitChild? row21109Orientation.signs box21109_9_gram5_run32 0 0 1 2 (70784755447350) true = box21109_9_gram5_right := by decide +kernel

private def box21109_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram5_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_9_gram6_run0 : Option (Grid 12) := box21109_9_gram6_run0Rows.map Grid.ofRows
private theorem box21109_9_gram6_run0_eq : (box21109_9_gram5_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_9_gram6_run0 := by decide +kernel

private theorem box21109_9_gram6_run : box21109_9_gram5_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_9_gram6_run0 :=
  box21109_9_gram6_run0_eq

def box21109_9_gram6 : Tree 12 := .close 2 0x10323251
private theorem box21109_9_gram6_checked : box21109_9_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram6_run (by decide +kernel)

private def box21109_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram5_right.bind (run row21109Orientation.signs 32 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a4909640634061405410b7a8b397907673858175a054a7937453a2538253654360527642a7327532713282715431423176216521732153215021a490712042103210))).map Grid.toRows)
private def box21109_9_gram7_run0 : Option (Grid 12) := box21109_9_gram7_run0Rows.map Grid.ofRows
private theorem box21109_9_gram7_run0_eq : (box21109_9_gram5_right.bind (run row21109Orientation.signs 32 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a4909640634061405410b7a8b397907673858175a054a7937453a2538253654360527642a7327532713282715431423176216521732153215021a490712042103210)) = box21109_9_gram7_run0 := by decide +kernel

private def box21109_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram7_run0.bind (run row21109Orientation.signs 32 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a490))).map Grid.toRows)
private def box21109_9_gram7_run32 : Option (Grid 12) := box21109_9_gram7_run32Rows.map Grid.ofRows
private theorem box21109_9_gram7_run32_eq : (box21109_9_gram7_run0.bind (run row21109Orientation.signs 32 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a490)) = box21109_9_gram7_run32 := by decide +kernel

private def box21109_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram7_run32.bind (run row21109Orientation.signs 18 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073))).map Grid.toRows)
private def box21109_9_gram7_run64 : Option (Grid 12) := box21109_9_gram7_run64Rows.map Grid.ofRows
private theorem box21109_9_gram7_run64_eq : (box21109_9_gram7_run32.bind (run row21109Orientation.signs 18 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073)) = box21109_9_gram7_run64 := by decide +kernel

private theorem box21109_9_gram7_run : box21109_9_gram5_right.bind (run row21109Orientation.signs 82 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a4909640634061405410b7a8b397907673858175a054a7937453a2538253654360527642a7327532713282715431423176216521732153215021a490712042103210) = box21109_9_gram7_run64 :=
  run_from_eq row21109Orientation.signs 32 50 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a4909640634061405410b7a8b397907673858175a054a7937453a2538253654360527642a7327532713282715431423176216521732153215021a490712042103210 box21109_9_gram7_run0_eq (run_from_eq row21109Orientation.signs 32 18 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a490 box21109_9_gram7_run32_eq (box21109_9_gram7_run64_eq))

def box21109_9_gram7 : Tree 12 := .close 82 0xa094a084a48380438072846282618621a490614086baa6b890b78175b064a054b083b073605275328132827186216521a690a4909640614086baa6b8b7a890b7b497b39673858175a054b083654380726052a732753281328032867186216521a690a4909640634061405410b7a8b397907673858175a054a7937453a2538253654360527642a7327532713282715431423176216521732153215021a490712042103210
private theorem box21109_9_gram7_checked : box21109_9_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram7_run (by decide +kernel)

def box21109_9_gram5 : Tree 12 := .split 49 0xa054a490a054a490a054a490a054a490a054a490964090b7a054b083a490a054a490b3a5a054b5736543a4906340614090b7b3a5a054b083b5736052a49090b7b3a5a054b083b57365439041634091b7b187b087b375b175b5736052735175207120 1 2 (70784755447350) box21109_9_gram6 box21109_9_gram7
private theorem box21109_9_gram5_checked : box21109_9_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram5_run box21109_9_gram5_left_eq box21109_9_gram5_right_eq box21109_9_gram6_checked box21109_9_gram7_checked

private theorem box21109_9_gram8_run : box21109_9_gram4_right.bind (run row21109Orientation.signs 0 0x0) = box21109_9_gram4_right :=
  run_from_zero row21109Orientation.signs 0 box21109_9_gram4_right

private def box21109_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram4_right 0 0 1 2 (70784755447350) false).map Grid.toRows)
private def box21109_9_gram8_left : Option (Grid 12) := box21109_9_gram8_leftRows.map Grid.ofRows
private theorem box21109_9_gram8_left_eq : splitChild? row21109Orientation.signs box21109_9_gram4_right 0 0 1 2 (70784755447350) false = box21109_9_gram8_left := by decide +kernel

private def box21109_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram4_right 0 0 1 2 (70784755447350) true).map Grid.toRows)
private def box21109_9_gram8_right : Option (Grid 12) := box21109_9_gram8_rightRows.map Grid.ofRows
private theorem box21109_9_gram8_right_eq : splitChild? row21109Orientation.signs box21109_9_gram4_right 0 0 1 2 (70784755447350) true = box21109_9_gram8_right := by decide +kernel

private def box21109_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram8_left.bind (run row21109Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21109_9_gram9_run0 : Option (Grid 12) := box21109_9_gram9_run0Rows.map Grid.ofRows
private theorem box21109_9_gram9_run0_eq : (box21109_9_gram8_left.bind (run row21109Orientation.signs 2 0x10323251)) = box21109_9_gram9_run0 := by decide +kernel

private theorem box21109_9_gram9_run : box21109_9_gram8_left.bind (run row21109Orientation.signs 2 0x10323251) = box21109_9_gram9_run0 :=
  box21109_9_gram9_run0_eq

def box21109_9_gram9 : Tree 12 := .close 2 0x10323251
private theorem box21109_9_gram9_checked : box21109_9_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram9_run (by decide +kernel)

private def box21109_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram8_right.bind (run row21109Orientation.signs 32 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b2836543b3a2652163406140a054b28380436052904165216140541091b7b3a5b1a57385b375b5738453a25382536543a432a1328271732153215021712042103210))).map Grid.toRows)
private def box21109_9_gram10_run0 : Option (Grid 12) := box21109_9_gram10_run0Rows.map Grid.ofRows
private theorem box21109_9_gram10_run0_eq : (box21109_9_gram8_right.bind (run row21109Orientation.signs 32 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b2836543b3a2652163406140a054b28380436052904165216140541091b7b3a5b1a57385b375b5738453a25382536543a432a1328271732153215021712042103210)) = box21109_9_gram10_run0 := by decide +kernel

private def box21109_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram10_run0.bind (run row21109Orientation.signs 32 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b283))).map Grid.toRows)
private def box21109_9_gram10_run32 : Option (Grid 12) := box21109_9_gram10_run32Rows.map Grid.ofRows
private theorem box21109_9_gram10_run32_eq : (box21109_9_gram10_run0.bind (run row21109Orientation.signs 32 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b283)) = box21109_9_gram10_run32 := by decide +kernel

private def box21109_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram10_run32.bind (run row21109Orientation.signs 27 0x907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076654360527621))).map Grid.toRows)
private def box21109_9_gram10_run64 : Option (Grid 12) := box21109_9_gram10_run64Rows.map Grid.ofRows
private theorem box21109_9_gram10_run64_eq : (box21109_9_gram10_run32.bind (run row21109Orientation.signs 27 0x907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076654360527621)) = box21109_9_gram10_run64 := by decide +kernel

private theorem box21109_9_gram10_run : box21109_9_gram8_right.bind (run row21109Orientation.signs 91 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b2836543b3a2652163406140a054b28380436052904165216140541091b7b3a5b1a57385b375b5738453a25382536543a432a1328271732153215021712042103210) = box21109_9_gram10_run64 :=
  run_from_eq row21109Orientation.signs 32 59 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b2836543b3a2652163406140a054b28380436052904165216140541091b7b3a5b1a57385b375b5738453a25382536543a432a1328271732153215021712042103210 box21109_9_gram10_run0_eq (run_from_eq row21109Orientation.signs 32 27 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b283 box21109_9_gram10_run32_eq (box21109_9_gram10_run64_eq))

private def box21109_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram10_run64 0 0 0 7 (167623855572517) false).map Grid.toRows)
private def box21109_9_gram10_left : Option (Grid 12) := box21109_9_gram10_leftRows.map Grid.ofRows
private theorem box21109_9_gram10_left_eq : splitChild? row21109Orientation.signs box21109_9_gram10_run64 0 0 0 7 (167623855572517) false = box21109_9_gram10_left := by decide +kernel

private def box21109_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram10_run64 0 0 0 7 (167623855572517) true).map Grid.toRows)
private def box21109_9_gram10_right : Option (Grid 12) := box21109_9_gram10_rightRows.map Grid.ofRows
private theorem box21109_9_gram10_right_eq : splitChild? row21109Orientation.signs box21109_9_gram10_run64 0 0 0 7 (167623855572517) true = box21109_9_gram10_right := by decide +kernel

private def box21109_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram10_left.bind (run row21109Orientation.signs 32 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a054654360528671862176216521a690a490964063406140b38790766543605276216521964063406140b7a89076a79365436052a73282717621652173219640634061407120))).map Grid.toRows)
private def box21109_9_gram11_run0 : Option (Grid 12) := box21109_9_gram11_run0Rows.map Grid.ofRows
private theorem box21109_9_gram11_run0_eq : (box21109_9_gram10_left.bind (run row21109Orientation.signs 32 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a054654360528671862176216521a690a490964063406140b38790766543605276216521964063406140b7a89076a79365436052a73282717621652173219640634061407120)) = box21109_9_gram11_run0 := by decide +kernel

private def box21109_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram11_run0.bind (run row21109Orientation.signs 32 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a05465436052))).map Grid.toRows)
private def box21109_9_gram11_run32 : Option (Grid 12) := box21109_9_gram11_run32Rows.map Grid.ofRows
private theorem box21109_9_gram11_run32_eq : (box21109_9_gram11_run0.bind (run row21109Orientation.signs 32 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a05465436052)) = box21109_9_gram11_run32 := by decide +kernel

private def box21109_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram11_run32.bind (run row21109Orientation.signs 11 0x81628132826186baa6b86184a690964086baa6b890b7))).map Grid.toRows)
private def box21109_9_gram11_run64 : Option (Grid 12) := box21109_9_gram11_run64Rows.map Grid.ofRows
private theorem box21109_9_gram11_run64_eq : (box21109_9_gram11_run32.bind (run row21109Orientation.signs 11 0x81628132826186baa6b86184a690964086baa6b890b7)) = box21109_9_gram11_run64 := by decide +kernel

private theorem box21109_9_gram11_run : box21109_9_gram10_left.bind (run row21109Orientation.signs 75 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a054654360528671862176216521a690a490964063406140b38790766543605276216521964063406140b7a89076a79365436052a73282717621652173219640634061407120) = box21109_9_gram11_run64 :=
  run_from_eq row21109Orientation.signs 32 43 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a054654360528671862176216521a690a490964063406140b38790766543605276216521964063406140b7a89076a79365436052a73282717621652173219640634061407120 box21109_9_gram11_run0_eq (run_from_eq row21109Orientation.signs 32 11 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a05465436052 box21109_9_gram11_run32_eq (box21109_9_gram11_run64_eq))

def box21109_9_gram11 : Tree 12 := .close 75 0x81628132826186baa6b86184a690964086baa6b890b7b096b08690768064a690964086baa6b89076a054b0836052862176216521a690a490964086baa6b89076a054a690a4909640614086baa6b89076a054654360528671862176216521a690a490964063406140b38790766543605276216521964063406140b7a89076a79365436052a73282717621652173219640634061407120
private theorem box21109_9_gram11_checked : box21109_9_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram11_run (by decide +kernel)

private def box21109_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram10_right.bind (run row21109Orientation.signs 10 0x9076b175b5739640907696409076762175207120))).map Grid.toRows)
private def box21109_9_gram12_run0 : Option (Grid 12) := box21109_9_gram12_run0Rows.map Grid.ofRows
private theorem box21109_9_gram12_run0_eq : (box21109_9_gram10_right.bind (run row21109Orientation.signs 10 0x9076b175b5739640907696409076762175207120)) = box21109_9_gram12_run0 := by decide +kernel

private theorem box21109_9_gram12_run : box21109_9_gram10_right.bind (run row21109Orientation.signs 10 0x9076b175b5739640907696409076762175207120) = box21109_9_gram12_run0 :=
  box21109_9_gram12_run0_eq

private def box21109_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram12_run0 0 0 1 2 (78314381559855) false).map Grid.toRows)
private def box21109_9_gram12_left : Option (Grid 12) := box21109_9_gram12_leftRows.map Grid.ofRows
private theorem box21109_9_gram12_left_eq : splitChild? row21109Orientation.signs box21109_9_gram12_run0 0 0 1 2 (78314381559855) false = box21109_9_gram12_left := by decide +kernel

private def box21109_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram12_run0 0 0 1 2 (78314381559855) true).map Grid.toRows)
private def box21109_9_gram12_right : Option (Grid 12) := box21109_9_gram12_rightRows.map Grid.ofRows
private theorem box21109_9_gram12_right_eq : splitChild? row21109Orientation.signs box21109_9_gram12_run0 0 0 1 2 (78314381559855) true = box21109_9_gram12_right := by decide +kernel

private def box21109_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram12_left.bind (run row21109Orientation.signs 19 0xa8b68671a690964086baa6b89076a054a4538132867182715431a62176215321502196407120))).map Grid.toRows)
private def box21109_9_gram13_run0 : Option (Grid 12) := box21109_9_gram13_run0Rows.map Grid.ofRows
private theorem box21109_9_gram13_run0_eq : (box21109_9_gram12_left.bind (run row21109Orientation.signs 19 0xa8b68671a690964086baa6b89076a054a4538132867182715431a62176215321502196407120)) = box21109_9_gram13_run0 := by decide +kernel

private theorem box21109_9_gram13_run : box21109_9_gram12_left.bind (run row21109Orientation.signs 19 0xa8b68671a690964086baa6b89076a054a4538132867182715431a62176215321502196407120) = box21109_9_gram13_run0 :=
  box21109_9_gram13_run0_eq

def box21109_9_gram13 : Tree 12 := .close 19 0xa8b68671a690964086baa6b89076a054a4538132867182715431a62176215321502196407120
private theorem box21109_9_gram13_checked : box21109_9_gram13.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box21109_9_gram13_run (by decide +kernel)

private def box21109_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram12_right.bind (run row21109Orientation.signs 32 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732b271b2617621652196406140b7a8b4979076b1a57385a793b573b1737453a253b3a260526542a7327532a1324231762165217321532150219640712042103210))).map Grid.toRows)
private def box21109_9_gram14_run0 : Option (Grid 12) := box21109_9_gram14_run0Rows.map Grid.ofRows
private theorem box21109_9_gram14_run0_eq : (box21109_9_gram12_right.bind (run row21109Orientation.signs 32 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732b271b2617621652196406140b7a8b4979076b1a57385a793b573b1737453a253b3a260526542a7327532a1324231762165217321532150219640712042103210)) = box21109_9_gram14_run0 := by decide +kernel

private def box21109_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram14_run0.bind (run row21109Orientation.signs 19 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732))).map Grid.toRows)
private def box21109_9_gram14_run32 : Option (Grid 12) := box21109_9_gram14_run32Rows.map Grid.ofRows
private theorem box21109_9_gram14_run32_eq : (box21109_9_gram14_run0.bind (run row21109Orientation.signs 19 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732)) = box21109_9_gram14_run32 := by decide +kernel

private theorem box21109_9_gram14_run : box21109_9_gram12_right.bind (run row21109Orientation.signs 51 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732b271b2617621652196406140b7a8b4979076b1a57385a793b573b1737453a253b3a260526542a7327532a1324231762165217321532150219640712042103210) = box21109_9_gram14_run32 :=
  run_from_eq row21109Orientation.signs 32 19 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732b271b2617621652196406140b7a8b4979076b1a57385a793b573b1737453a253b3a260526542a7327532a1324231762165217321532150219640712042103210 box21109_9_gram14_run0_eq (box21109_9_gram14_run32_eq)

def box21109_9_gram14 : Tree 12 := .close 51 0xb462b271b721b490b140b210b7a890b7b497b096b176b064b0737453b3a2b462b1626052a732b271b2617621652196406140b7a8b4979076b1a57385a793b573b1737453a253b3a260526542a7327532a1324231762165217321532150219640712042103210
private theorem box21109_9_gram14_checked : box21109_9_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box21109_9_gram14_run (by decide +kernel)

def box21109_9_gram12 : Tree 12 := .split 10 0x9076b175b5739640907696409076762175207120 1 2 (78314381559855) box21109_9_gram13 box21109_9_gram14
private theorem box21109_9_gram12_checked : box21109_9_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram12_run box21109_9_gram12_left_eq box21109_9_gram12_right_eq box21109_9_gram13_checked box21109_9_gram14_checked

def box21109_9_gram10 : Tree 12 := .split 91 0x90766543605276216521964063406140907665436052652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360526521964063406140907665436052762165219640634061409076605265437621652196406340614090b7b083b3a26052b2836543b3a2652163406140a054b28380436052904165216140541091b7b3a5b1a57385b375b5738453a25382536543a432a1328271732153215021712042103210 0 7 (167623855572517) box21109_9_gram11 box21109_9_gram12
private theorem box21109_9_gram10_checked : box21109_9_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram10_run box21109_9_gram10_left_eq box21109_9_gram10_right_eq box21109_9_gram11_checked box21109_9_gram12_checked

def box21109_9_gram8 : Tree 12 := .split 0 0x0 1 2 (70784755447350) box21109_9_gram9 box21109_9_gram10
private theorem box21109_9_gram8_checked : box21109_9_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram8_run box21109_9_gram8_left_eq box21109_9_gram8_right_eq box21109_9_gram9_checked box21109_9_gram10_checked

def box21109_9_gram4 : Tree 12 := .split 10 0x6543634060526543634060526543634060526543 0 7 (159430516701293) box21109_9_gram5 box21109_9_gram8
theorem box21109_9_gram4_checked : box21109_9_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram4_run box21109_9_gram4_left_eq box21109_9_gram4_right_eq box21109_9_gram5_checked box21109_9_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
