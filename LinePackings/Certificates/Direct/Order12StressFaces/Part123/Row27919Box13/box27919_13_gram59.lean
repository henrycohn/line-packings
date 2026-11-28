module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram58_left.bind (run row27919Orientation.signs 4 0x8573615253414371))).map Grid.toRows)
private def box27919_13_gram59_run0 : Option (Grid 12) := box27919_13_gram59_run0Rows.map Grid.ofRows
private theorem box27919_13_gram59_run0_eq : (box27919_13_gram58_left.bind (run row27919Orientation.signs 4 0x8573615253414371)) = box27919_13_gram59_run0 := by decide +kernel

private theorem box27919_13_gram59_run : box27919_13_gram58_left.bind (run row27919Orientation.signs 4 0x8573615253414371) = box27919_13_gram59_run0 :=
  box27919_13_gram59_run0_eq

private def box27919_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram59_run0 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27919_13_gram59_left : Option (Grid 12) := box27919_13_gram59_leftRows.map Grid.ofRows
private theorem box27919_13_gram59_left_eq : splitChild? row27919Orientation.signs box27919_13_gram59_run0 0 0 1 7 (-104269197212973) false = box27919_13_gram59_left := by decide +kernel

private def box27919_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram59_run0 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27919_13_gram59_right : Option (Grid 12) := box27919_13_gram59_rightRows.map Grid.ofRows
private theorem box27919_13_gram59_right_eq : splitChild? row27919Orientation.signs box27919_13_gram59_run0 0 0 1 7 (-104269197212973) true = box27919_13_gram59_right := by decide +kernel

private def box27919_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram59_left.bind (run row27919Orientation.signs 32 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2b28121306320321063b9b35260522130321096b75287b475b37585738273817350739753b051534121303210b1758175b78176815471437182713271b7517031))).map Grid.toRows)
private def box27919_13_gram60_run0 : Option (Grid 12) := box27919_13_gram60_run0Rows.map Grid.ofRows
private theorem box27919_13_gram60_run0_eq : (box27919_13_gram59_left.bind (run row27919Orientation.signs 32 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2b28121306320321063b9b35260522130321096b75287b475b37585738273817350739753b051534121303210b1758175b78176815471437182713271b7517031)) = box27919_13_gram60_run0 := by decide +kernel

private def box27919_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram60_run0.bind (run row27919Orientation.signs 21 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2))).map Grid.toRows)
private def box27919_13_gram60_run32 : Option (Grid 12) := box27919_13_gram60_run32Rows.map Grid.ofRows
private theorem box27919_13_gram60_run32_eq : (box27919_13_gram60_run0.bind (run row27919Orientation.signs 21 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2)) = box27919_13_gram60_run32 := by decide +kernel

private theorem box27919_13_gram60_run : box27919_13_gram59_left.bind (run row27919Orientation.signs 53 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2b28121306320321063b9b35260522130321096b75287b475b37585738273817350739753b051534121303210b1758175b78176815471437182713271b7517031) = box27919_13_gram60_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2b28121306320321063b9b35260522130321096b75287b475b37585738273817350739753b051534121303210b1758175b78176815471437182713271b7517031 box27919_13_gram60_run0_eq (box27919_13_gram60_run32_eq)

private def box27919_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram60_run32 0 0 3 7 (55689042631948) false).map Grid.toRows)
private def box27919_13_gram60_left : Option (Grid 12) := box27919_13_gram60_leftRows.map Grid.ofRows
private theorem box27919_13_gram60_left_eq : splitChild? row27919Orientation.signs box27919_13_gram60_run32 0 0 3 7 (55689042631948) false = box27919_13_gram60_left := by decide +kernel

private def box27919_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram60_run32 0 0 3 7 (55689042631948) true).map Grid.toRows)
private def box27919_13_gram60_right : Option (Grid 12) := box27919_13_gram60_rightRows.map Grid.ofRows
private theorem box27919_13_gram60_right_eq : splitChild? row27919Orientation.signs box27919_13_gram60_run32 0 0 3 7 (55689042631948) true = box27919_13_gram60_right := by decide +kernel

private def box27919_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram60_left.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a79163b95287b785b375a19496738573917390739753945365b2b35263527632b481b281b08184715341403163b95287b375b0848573827381738073965343717031))).map Grid.toRows)
private def box27919_13_gram61_run0 : Option (Grid 12) := box27919_13_gram61_run0Rows.map Grid.ofRows
private theorem box27919_13_gram61_run0_eq : (box27919_13_gram60_left.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a79163b95287b785b375a19496738573917390739753945365b2b35263527632b481b281b08184715341403163b95287b375b0848573827381738073965343717031)) = box27919_13_gram61_run0 := by decide +kernel

private def box27919_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram61_run0.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a791))).map Grid.toRows)
private def box27919_13_gram61_run32 : Option (Grid 12) := box27919_13_gram61_run32Rows.map Grid.ofRows
private theorem box27919_13_gram61_run32_eq : (box27919_13_gram61_run0.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a791)) = box27919_13_gram61_run32 := by decide +kernel

private def box27919_13_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram61_run32.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a062))).map Grid.toRows)
private def box27919_13_gram61_run64 : Option (Grid 12) := box27919_13_gram61_run64Rows.map Grid.ofRows
private theorem box27919_13_gram61_run64_eq : (box27919_13_gram61_run32.bind (run row27919Orientation.signs 32 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a062)) = box27919_13_gram61_run64 := by decide +kernel

private def box27919_13_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram61_run64.bind (run row27919Orientation.signs 12 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b2))).map Grid.toRows)
private def box27919_13_gram61_run96 : Option (Grid 12) := box27919_13_gram61_run96Rows.map Grid.ofRows
private theorem box27919_13_gram61_run96_eq : (box27919_13_gram61_run64.bind (run row27919Orientation.signs 12 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b2)) = box27919_13_gram61_run96 := by decide +kernel

private theorem box27919_13_gram61_run : box27919_13_gram60_left.bind (run row27919Orientation.signs 108 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a79163b95287b785b375a19496738573917390739753945365b2b35263527632b481b281b08184715341403163b95287b375b0848573827381738073965343717031) = box27919_13_gram61_run96 :=
  run_from_eq row27919Orientation.signs 32 76 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a79163b95287b785b375a19496738573917390739753945365b2b35263527632b481b281b08184715341403163b95287b375b0848573827381738073965343717031 box27919_13_gram61_run0_eq (run_from_eq row27919Orientation.signs 32 44 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a791 box27919_13_gram61_run32_eq (run_from_eq row27919Orientation.signs 32 12 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a062 box27919_13_gram61_run64_eq (box27919_13_gram61_run96_eq)))

def box27919_13_gram61 : Tree 12 := .close 108 0x32a6a39696a563a5a395a57465a3a793a5939753a54395b265b2a352974194a0a7409620632063b9b3a9b2a692a532a5a395a295a074a793a593a543a062a352a291a590ba40a540a3b992a6a295a095a1749673a543a0627632a791a391a291a041ba40632063b992a6a295b084a574a17496736073a06263527632a791a291a04163b9b475a17496736073925365b2b35263527632a79163b95287b785b375a19496738573917390739753945365b2b35263527632b481b281b08184715341403163b95287b375b0848573827381738073965343717031
private theorem box27919_13_gram61_checked : box27919_13_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram61_run (by decide +kernel)

private def box27919_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram60_right.bind (run row27919Orientation.signs 22 0x63b99673925363527632321063b9967365b263527632502121303210213063b95287857382739753b3523271))).map Grid.toRows)
private def box27919_13_gram62_run0 : Option (Grid 12) := box27919_13_gram62_run0Rows.map Grid.ofRows
private theorem box27919_13_gram62_run0_eq : (box27919_13_gram60_right.bind (run row27919Orientation.signs 22 0x63b99673925363527632321063b9967365b263527632502121303210213063b95287857382739753b3523271)) = box27919_13_gram62_run0 := by decide +kernel

private theorem box27919_13_gram62_run : box27919_13_gram60_right.bind (run row27919Orientation.signs 22 0x63b99673925363527632321063b9967365b263527632502121303210213063b95287857382739753b3523271) = box27919_13_gram62_run0 :=
  box27919_13_gram62_run0_eq

private def box27919_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram62_run0 0 0 1 7 (-109739690435162) false).map Grid.toRows)
private def box27919_13_gram62_left : Option (Grid 12) := box27919_13_gram62_leftRows.map Grid.ofRows
private theorem box27919_13_gram62_left_eq : splitChild? row27919Orientation.signs box27919_13_gram62_run0 0 0 1 7 (-109739690435162) false = box27919_13_gram62_left := by decide +kernel

private def box27919_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram62_run0 0 0 1 7 (-109739690435162) true).map Grid.toRows)
private def box27919_13_gram62_right : Option (Grid 12) := box27919_13_gram62_rightRows.map Grid.ofRows
private theorem box27919_13_gram62_right_eq : splitChild? row27919Orientation.signs box27919_13_gram62_run0 0 0 1 7 (-109739690435162) true = box27919_13_gram62_right := by decide +kernel

private def box27919_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram62_left.bind (run row27919Orientation.signs 32 0xa653a543a35263526532a590321063b9a395a095b375a54395b265b2a562a062b3526532a291b28153419670213063b95287b375b175a394a1949173817390736073945392537632b78154714371827132717031))).map Grid.toRows)
private def box27919_13_gram63_run0 : Option (Grid 12) := box27919_13_gram63_run0Rows.map Grid.ofRows
private theorem box27919_13_gram63_run0_eq : (box27919_13_gram62_left.bind (run row27919Orientation.signs 32 0xa653a543a35263526532a590321063b9a395a095b375a54395b265b2a562a062b3526532a291b28153419670213063b95287b375b175a394a1949173817390736073945392537632b78154714371827132717031)) = box27919_13_gram63_run0 := by decide +kernel

private def box27919_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram63_run0.bind (run row27919Orientation.signs 10 0xa653a543a35263526532a590321063b9a395a095))).map Grid.toRows)
private def box27919_13_gram63_run32 : Option (Grid 12) := box27919_13_gram63_run32Rows.map Grid.ofRows
private theorem box27919_13_gram63_run32_eq : (box27919_13_gram63_run0.bind (run row27919Orientation.signs 10 0xa653a543a35263526532a590321063b9a395a095)) = box27919_13_gram63_run32 := by decide +kernel

private theorem box27919_13_gram63_run : box27919_13_gram62_left.bind (run row27919Orientation.signs 42 0xa653a543a35263526532a590321063b9a395a095b375a54395b265b2a562a062b3526532a291b28153419670213063b95287b375b175a394a1949173817390736073945392537632b78154714371827132717031) = box27919_13_gram63_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0xa653a543a35263526532a590321063b9a395a095b375a54395b265b2a562a062b3526532a291b28153419670213063b95287b375b175a394a1949173817390736073945392537632b78154714371827132717031 box27919_13_gram63_run0_eq (box27919_13_gram63_run32_eq)

def box27919_13_gram63 : Tree 12 := .close 42 0xa653a543a35263526532a590321063b9a395a095b375a54395b265b2a562a062b3526532a291b28153419670213063b95287b375b175a394a1949173817390736073945392537632b78154714371827132717031
private theorem box27919_13_gram63_checked : box27919_13_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram63_run (by decide +kernel)

private def box27919_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram62_right.bind (run row27919Orientation.signs 32 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062a3526352a590a74063b95287a395a295a095b375857390739753a54365b2a062a291b2814251a5415341a0414031a394a1949173817360739453547143717031))).map Grid.toRows)
private def box27919_13_gram64_run0 : Option (Grid 12) := box27919_13_gram64_run0Rows.map Grid.ofRows
private theorem box27919_13_gram64_run0_eq : (box27919_13_gram62_right.bind (run row27919Orientation.signs 32 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062a3526352a590a74063b95287a395a295a095b375857390739753a54365b2a062a291b2814251a5415341a0414031a394a1949173817360739453547143717031)) = box27919_13_gram64_run0 := by decide +kernel

private def box27919_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram64_run0.bind (run row27919Orientation.signs 14 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062))).map Grid.toRows)
private def box27919_13_gram64_run32 : Option (Grid 12) := box27919_13_gram64_run32Rows.map Grid.ofRows
private theorem box27919_13_gram64_run32_eq : (box27919_13_gram64_run0.bind (run row27919Orientation.signs 14 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062)) = box27919_13_gram64_run32 := by decide +kernel

private theorem box27919_13_gram64_run : box27919_13_gram62_right.bind (run row27919Orientation.signs 46 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062a3526352a590a74063b95287a395a295a095b375857390739753a54365b2a062a291b2814251a5415341a0414031a394a1949173817360739453547143717031) = box27919_13_gram64_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062a3526352a590a74063b95287a395a295a095b375857390739753a54365b2a062a291b2814251a5415341a0414031a394a1949173817360739453547143717031 box27919_13_gram64_run0_eq (box27919_13_gram64_run32_eq)

def box27919_13_gram64 : Tree 12 := .close 46 0x20a5a095a26550a4a574a274a074a75465a3a793a593a54365b2a062a3526352a590a74063b95287a395a295a095b375857390739753a54365b2a062a291b2814251a5415341a0414031a394a1949173817360739453547143717031
private theorem box27919_13_gram64_checked : box27919_13_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram64_run (by decide +kernel)

def box27919_13_gram62 : Tree 12 := .split 22 0x63b99673925363527632321063b9967365b263527632502121303210213063b95287857382739753b3523271 1 7 (-109739690435162) box27919_13_gram63 box27919_13_gram64
private theorem box27919_13_gram62_checked : box27919_13_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram62_run box27919_13_gram62_left_eq box27919_13_gram62_right_eq box27919_13_gram63_checked box27919_13_gram64_checked

def box27919_13_gram60 : Tree 12 := .split 53 0x63b9965363b9965321306320321063b9965365b2b28150212130321063b996532130321063b9965365b2b28121306320321063b9b35260522130321096b75287b475b37585738273817350739753b051534121303210b1758175b78176815471437182713271b7517031 3 7 (55689042631948) box27919_13_gram61 box27919_13_gram62
private theorem box27919_13_gram60_checked : box27919_13_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram60_run box27919_13_gram60_left_eq box27919_13_gram60_right_eq box27919_13_gram61_checked box27919_13_gram62_checked

private def box27919_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram59_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_13_gram65_run0 : Option (Grid 12) := box27919_13_gram65_run0Rows.map Grid.ofRows
private theorem box27919_13_gram65_run0_eq : (box27919_13_gram59_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_13_gram65_run0 := by decide +kernel

private theorem box27919_13_gram65_run : box27919_13_gram59_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_13_gram65_run0 :=
  box27919_13_gram65_run0_eq

private def box27919_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram65_run0 0 0 3 7 (55689042631948) false).map Grid.toRows)
private def box27919_13_gram65_left : Option (Grid 12) := box27919_13_gram65_leftRows.map Grid.ofRows
private theorem box27919_13_gram65_left_eq : splitChild? row27919Orientation.signs box27919_13_gram65_run0 0 0 3 7 (55689042631948) false = box27919_13_gram65_left := by decide +kernel

private def box27919_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram65_run0 0 0 3 7 (55689042631948) true).map Grid.toRows)
private def box27919_13_gram65_right : Option (Grid 12) := box27919_13_gram65_rightRows.map Grid.ofRows
private theorem box27919_13_gram65_right_eq : splitChild? row27919Orientation.signs box27919_13_gram65_run0 0 0 3 7 (55689042631948) true = box27919_13_gram65_right := by decide +kernel

private def box27919_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram65_left.bind (run row27919Orientation.signs 32 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253a543a352a395a574a593a352a791a574a174a791a174a253a791a574a174a791a174a791a1749253a7915287a194857382739173975394535341327043717031))).map Grid.toRows)
private def box27919_13_gram66_run0 : Option (Grid 12) := box27919_13_gram66_run0Rows.map Grid.ofRows
private theorem box27919_13_gram66_run0_eq : (box27919_13_gram65_left.bind (run row27919Orientation.signs 32 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253a543a352a395a574a593a352a791a574a174a791a174a253a791a574a174a791a174a791a1749253a7915287a194857382739173975394535341327043717031)) = box27919_13_gram66_run0 := by decide +kernel

private def box27919_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram66_run0.bind (run row27919Orientation.signs 18 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253))).map Grid.toRows)
private def box27919_13_gram66_run32 : Option (Grid 12) := box27919_13_gram66_run32Rows.map Grid.ofRows
private theorem box27919_13_gram66_run32_eq : (box27919_13_gram66_run0.bind (run row27919Orientation.signs 18 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253)) = box27919_13_gram66_run32 := by decide +kernel

private theorem box27919_13_gram66_run : box27919_13_gram65_left.bind (run row27919Orientation.signs 50 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253a543a352a395a574a593a352a791a574a174a791a174a253a791a574a174a791a174a791a1749253a7915287a194857382739173975394535341327043717031) = box27919_13_gram66_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253a543a352a395a574a593a352a791a574a174a791a174a253a791a574a174a791a174a791a1749253a7915287a194857382739173975394535341327043717031 box27919_13_gram66_run0_eq (box27919_13_gram66_run32_eq)

def box27919_13_gram66 : Tree 12 := .close 50 0x91a2a15291529132a251213092a532a5a395a574a174a793a593a753a543a352a593a253a543a352a395a574a593a352a791a574a174a791a174a253a791a574a174a791a174a791a1749253a7915287a194857382739173975394535341327043717031
private theorem box27919_13_gram66_checked : box27919_13_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram66_run (by decide +kernel)

private def box27919_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram65_right.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_13_gram67_run0 : Option (Grid 12) := box27919_13_gram67_run0Rows.map Grid.ofRows
private theorem box27919_13_gram67_run0_eq : (box27919_13_gram65_right.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_13_gram67_run0 := by decide +kernel

private theorem box27919_13_gram67_run : box27919_13_gram65_right.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_13_gram67_run0 :=
  box27919_13_gram67_run0_eq

private def box27919_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram67_run0 0 0 1 7 (-98798703990784) false).map Grid.toRows)
private def box27919_13_gram67_left : Option (Grid 12) := box27919_13_gram67_leftRows.map Grid.ofRows
private theorem box27919_13_gram67_left_eq : splitChild? row27919Orientation.signs box27919_13_gram67_run0 0 0 1 7 (-98798703990784) false = box27919_13_gram67_left := by decide +kernel

private def box27919_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram67_run0 0 0 1 7 (-98798703990784) true).map Grid.toRows)
private def box27919_13_gram67_right : Option (Grid 12) := box27919_13_gram67_rightRows.map Grid.ofRows
private theorem box27919_13_gram67_right_eq : splitChild? row27919Orientation.signs box27919_13_gram67_run0 0 0 1 7 (-98798703990784) true = box27919_13_gram67_right := by decide +kernel

private def box27919_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram67_left.bind (run row27919Orientation.signs 32 0xa154a143a592a192a5329132213092a532a5a395a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a194917394535471437182717031))).map Grid.toRows)
private def box27919_13_gram68_run0 : Option (Grid 12) := box27919_13_gram68_run0Rows.map Grid.ofRows
private theorem box27919_13_gram68_run0_eq : (box27919_13_gram67_left.bind (run row27919Orientation.signs 32 0xa154a143a592a192a5329132213092a532a5a395a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a194917394535471437182717031)) = box27919_13_gram68_run0 := by decide +kernel

private def box27919_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram68_run0.bind (run row27919Orientation.signs 1 0xa154))).map Grid.toRows)
private def box27919_13_gram68_run32 : Option (Grid 12) := box27919_13_gram68_run32Rows.map Grid.ofRows
private theorem box27919_13_gram68_run32_eq : (box27919_13_gram68_run0.bind (run row27919Orientation.signs 1 0xa154)) = box27919_13_gram68_run32 := by decide +kernel

private theorem box27919_13_gram68_run : box27919_13_gram67_left.bind (run row27919Orientation.signs 33 0xa154a143a592a192a5329132213092a532a5a395a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a194917394535471437182717031) = box27919_13_gram68_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa154a143a592a192a5329132213092a532a5a395a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a194917394535471437182717031 box27919_13_gram68_run0_eq (box27919_13_gram68_run32_eq)

def box27919_13_gram68 : Tree 12 := .close 33 0xa154a143a592a192a5329132213092a532a5a395a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a194917394535471437182717031
private theorem box27919_13_gram68_checked : box27919_13_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram68_run (by decide +kernel)

private def box27919_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram67_right.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a274a5939253a543a352a39142715287a574a17485738273917321739753a791534142313270a19491739453547143717031))).map Grid.toRows)
private def box27919_13_gram69_run0 : Option (Grid 12) := box27919_13_gram69_run0Rows.map Grid.ofRows
private theorem box27919_13_gram69_run0_eq : (box27919_13_gram67_right.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a274a5939253a543a352a39142715287a574a17485738273917321739753a791534142313270a19491739453547143717031)) = box27919_13_gram69_run0 := by decide +kernel

private theorem box27919_13_gram69_run : box27919_13_gram67_right.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a274a5939253a543a352a39142715287a574a17485738273917321739753a791534142313270a19491739453547143717031) = box27919_13_gram69_run0 :=
  box27919_13_gram69_run0_eq

def box27919_13_gram69 : Tree 12 := .close 30 0xa354a593a352a395a295a274a5939253a543a352a39142715287a574a17485738273917321739753a791534142313270a19491739453547143717031
private theorem box27919_13_gram69_checked : box27919_13_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram69_run (by decide +kernel)

def box27919_13_gram67 : Tree 12 := .split 3 0x975353414371 1 7 (-98798703990784) box27919_13_gram68 box27919_13_gram69
private theorem box27919_13_gram67_checked : box27919_13_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram67_run box27919_13_gram67_left_eq box27919_13_gram67_right_eq box27919_13_gram68_checked box27919_13_gram69_checked

def box27919_13_gram65 : Tree 12 := .split 1 0x5471 3 7 (55689042631948) box27919_13_gram66 box27919_13_gram67
private theorem box27919_13_gram65_checked : box27919_13_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram65_run box27919_13_gram65_left_eq box27919_13_gram65_right_eq box27919_13_gram66_checked box27919_13_gram67_checked

def box27919_13_gram59 : Tree 12 := .split 4 0x8573615253414371 1 7 (-104269197212973) box27919_13_gram60 box27919_13_gram65
theorem box27919_13_gram59_checked : box27919_13_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram59_run box27919_13_gram59_left_eq box27919_13_gram59_right_eq box27919_13_gram60_checked box27919_13_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
