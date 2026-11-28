module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram415_run : box27686_3_gram407_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram407_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram407_right

private def box27686_3_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram407_right 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram415_left : Option (Grid 12) := box27686_3_gram415_leftRows.map Grid.ofRows
private theorem box27686_3_gram415_left_eq : splitChild? row27686Orientation.signs box27686_3_gram407_right 0 0 3 7 (34890056494875) false = box27686_3_gram415_left := by decide +kernel

private def box27686_3_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram407_right 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram415_right : Option (Grid 12) := box27686_3_gram415_rightRows.map Grid.ofRows
private theorem box27686_3_gram415_right_eq : splitChild? row27686Orientation.signs box27686_3_gram407_right 0 0 3 7 (34890056494875) true = box27686_3_gram415_right := by decide +kernel

private def box27686_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram415_left.bind (run row27686Orientation.signs 14 0x21737032213032102173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_3_gram416_run0 : Option (Grid 12) := box27686_3_gram416_run0Rows.map Grid.ofRows
private theorem box27686_3_gram416_run0_eq : (box27686_3_gram415_left.bind (run row27686Orientation.signs 14 0x21737032213032102173213032102173213032102173213032102173)) = box27686_3_gram416_run0 := by decide +kernel

private theorem box27686_3_gram416_run : box27686_3_gram415_left.bind (run row27686Orientation.signs 14 0x21737032213032102173213032102173213032102173213032102173) = box27686_3_gram416_run0 :=
  box27686_3_gram416_run0_eq

private def box27686_3_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram416_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram416_left : Option (Grid 12) := box27686_3_gram416_leftRows.map Grid.ofRows
private theorem box27686_3_gram416_left_eq : splitChild? row27686Orientation.signs box27686_3_gram416_run0 0 0 1 10 (86208089128671) false = box27686_3_gram416_left := by decide +kernel

private def box27686_3_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram416_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram416_right : Option (Grid 12) := box27686_3_gram416_rightRows.map Grid.ofRows
private theorem box27686_3_gram416_right_eq : splitChild? row27686Orientation.signs box27686_3_gram416_run0 0 0 1 10 (86208089128671) true = box27686_3_gram416_right := by decide +kernel

private def box27686_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram416_left.bind (run row27686Orientation.signs 32 0x97839810917497839810917497839810917497838073615287a1983052738173807387a175a153718173713287a12130321081732173713287a175a121303210))).map Grid.toRows)
private def box27686_3_gram417_run0 : Option (Grid 12) := box27686_3_gram417_run0Rows.map Grid.ofRows
private theorem box27686_3_gram417_run0_eq : (box27686_3_gram416_left.bind (run row27686Orientation.signs 32 0x97839810917497839810917497839810917497838073615287a1983052738173807387a175a153718173713287a12130321081732173713287a175a121303210)) = box27686_3_gram417_run0 := by decide +kernel

private theorem box27686_3_gram417_run : box27686_3_gram416_left.bind (run row27686Orientation.signs 32 0x97839810917497839810917497839810917497838073615287a1983052738173807387a175a153718173713287a12130321081732173713287a175a121303210) = box27686_3_gram417_run0 :=
  box27686_3_gram417_run0_eq

private def box27686_3_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram417_run0 0 0 1 7 (-42534325493465) false).map Grid.toRows)
private def box27686_3_gram417_left : Option (Grid 12) := box27686_3_gram417_leftRows.map Grid.ofRows
private theorem box27686_3_gram417_left_eq : splitChild? row27686Orientation.signs box27686_3_gram417_run0 0 0 1 7 (-42534325493465) false = box27686_3_gram417_left := by decide +kernel

private def box27686_3_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram417_run0 0 0 1 7 (-42534325493465) true).map Grid.toRows)
private def box27686_3_gram417_right : Option (Grid 12) := box27686_3_gram417_rightRows.map Grid.ofRows
private theorem box27686_3_gram417_right_eq : splitChild? row27686Orientation.signs box27686_3_gram417_run0 0 0 1 7 (-42534325493465) true = box27686_3_gram417_right := by decide +kernel

private def box27686_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram417_left.bind (run row27686Orientation.signs 14 0x87a187919731819098107194917497839173807387a1987197419180))).map Grid.toRows)
private def box27686_3_gram418_run0 : Option (Grid 12) := box27686_3_gram418_run0Rows.map Grid.ofRows
private theorem box27686_3_gram418_run0_eq : (box27686_3_gram417_left.bind (run row27686Orientation.signs 14 0x87a187919731819098107194917497839173807387a1987197419180)) = box27686_3_gram418_run0 := by decide +kernel

private theorem box27686_3_gram418_run : box27686_3_gram417_left.bind (run row27686Orientation.signs 14 0x87a187919731819098107194917497839173807387a1987197419180) = box27686_3_gram418_run0 :=
  box27686_3_gram418_run0_eq

def box27686_3_gram418 : Tree 12 := .close 14 0x87a187919731819098107194917497839173807387a1987197419180
private theorem box27686_3_gram418_checked : box27686_3_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram418_run (by decide +kernel)

private def box27686_3_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram417_right.bind (run row27686Orientation.signs 10 0x21655273618275a1537182718621827381732173))).map Grid.toRows)
private def box27686_3_gram419_run0 : Option (Grid 12) := box27686_3_gram419_run0Rows.map Grid.ofRows
private theorem box27686_3_gram419_run0_eq : (box27686_3_gram417_right.bind (run row27686Orientation.signs 10 0x21655273618275a1537182718621827381732173)) = box27686_3_gram419_run0 := by decide +kernel

private theorem box27686_3_gram419_run : box27686_3_gram417_right.bind (run row27686Orientation.signs 10 0x21655273618275a1537182718621827381732173) = box27686_3_gram419_run0 :=
  box27686_3_gram419_run0_eq

def box27686_3_gram419 : Tree 12 := .close 10 0x21655273618275a1537182718621827381732173
private theorem box27686_3_gram419_checked : box27686_3_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram419_run (by decide +kernel)

def box27686_3_gram417 : Tree 12 := .split 32 0x97839810917497839810917497839810917497838073615287a1983052738173807387a175a153718173713287a12130321081732173713287a175a121303210 1 7 (-42534325493465) box27686_3_gram418 box27686_3_gram419
private theorem box27686_3_gram417_checked : box27686_3_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram417_run box27686_3_gram417_left_eq box27686_3_gram417_right_eq box27686_3_gram418_checked box27686_3_gram419_checked

private def box27686_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram416_right.bind (run row27686Orientation.signs 32 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621632161a5817387a1a62161a5817387a1a62161a5a62161a58173a6216152a2735273713287a175a1a37153712130321087a321736372713275a1a37121303210))).map Grid.toRows)
private def box27686_3_gram420_run0 : Option (Grid 12) := box27686_3_gram420_run0Rows.map Grid.ofRows
private theorem box27686_3_gram420_run0_eq : (box27686_3_gram416_right.bind (run row27686Orientation.signs 32 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621632161a5817387a1a62161a5817387a1a62161a5a62161a58173a6216152a2735273713287a175a1a37153712130321087a321736372713275a1a37121303210)) = box27686_3_gram420_run0 := by decide +kernel

private def box27686_3_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram420_run0.bind (run row27686Orientation.signs 24 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621))).map Grid.toRows)
private def box27686_3_gram420_run32 : Option (Grid 12) := box27686_3_gram420_run32Rows.map Grid.ofRows
private theorem box27686_3_gram420_run32_eq : (box27686_3_gram420_run0.bind (run row27686Orientation.signs 24 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621)) = box27686_3_gram420_run32 := by decide +kernel

private theorem box27686_3_gram420_run : box27686_3_gram416_right.bind (run row27686Orientation.signs 56 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621632161a5817387a1a62161a5817387a1a62161a5a62161a58173a6216152a2735273713287a175a1a37153712130321087a321736372713275a1a37121303210) = box27686_3_gram420_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621632161a5817387a1a62161a5817387a1a62161a5a62161a58173a6216152a2735273713287a175a1a37153712130321087a321736372713275a1a37121303210 box27686_3_gram420_run0_eq (box27686_3_gram420_run32_eq)

private def box27686_3_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram420_run32 0 0 1 7 (-42534325493465) false).map Grid.toRows)
private def box27686_3_gram420_left : Option (Grid 12) := box27686_3_gram420_leftRows.map Grid.ofRows
private theorem box27686_3_gram420_left_eq : splitChild? row27686Orientation.signs box27686_3_gram420_run32 0 0 1 7 (-42534325493465) false = box27686_3_gram420_left := by decide +kernel

private def box27686_3_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram420_run32 0 0 1 7 (-42534325493465) true).map Grid.toRows)
private def box27686_3_gram420_right : Option (Grid 12) := box27686_3_gram420_rightRows.map Grid.ofRows
private theorem box27686_3_gram420_right_eq : splitChild? row27686Orientation.signs box27686_3_gram420_run32 0 0 1 7 (-42534325493465) true = box27686_3_gram420_right := by decide +kernel

private def box27686_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram420_left.bind (run row27686Orientation.signs 32 0x409898b696749783807397539543763287a17681648184716471547143719541403186218490984063a884a764a5a68543758573827381738073873287a175a1a47184715471a371537143718261703186217621))).map Grid.toRows)
private def box27686_3_gram421_run0 : Option (Grid 12) := box27686_3_gram421_run0Rows.map Grid.ofRows
private theorem box27686_3_gram421_run0_eq : (box27686_3_gram420_left.bind (run row27686Orientation.signs 32 0x409898b696749783807397539543763287a17681648184716471547143719541403186218490984063a884a764a5a68543758573827381738073873287a175a1a47184715471a371537143718261703186217621)) = box27686_3_gram421_run0 := by decide +kernel

private def box27686_3_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram421_run0.bind (run row27686Orientation.signs 10 0x409898b696749783807397539543763287a17681))).map Grid.toRows)
private def box27686_3_gram421_run32 : Option (Grid 12) := box27686_3_gram421_run32Rows.map Grid.ofRows
private theorem box27686_3_gram421_run32_eq : (box27686_3_gram421_run0.bind (run row27686Orientation.signs 10 0x409898b696749783807397539543763287a17681)) = box27686_3_gram421_run32 := by decide +kernel

private theorem box27686_3_gram421_run : box27686_3_gram420_left.bind (run row27686Orientation.signs 42 0x409898b696749783807397539543763287a17681648184716471547143719541403186218490984063a884a764a5a68543758573827381738073873287a175a1a47184715471a371537143718261703186217621) = box27686_3_gram421_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696749783807397539543763287a17681648184716471547143719541403186218490984063a884a764a5a68543758573827381738073873287a175a1a47184715471a371537143718261703186217621 box27686_3_gram421_run0_eq (box27686_3_gram421_run32_eq)

def box27686_3_gram421 : Tree 12 := .close 42 0x409898b696749783807397539543763287a17681648184716471547143719541403186218490984063a884a764a5a68543758573827381738073873287a175a1a47184715471a371537143718261703186217621
private theorem box27686_3_gram421_checked : box27686_3_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram421_run (by decide +kernel)

private def box27686_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram420_right.bind (run row27686Orientation.signs 10 0x8162813282718261213032106175217375a17621))).map Grid.toRows)
private def box27686_3_gram422_run0 : Option (Grid 12) := box27686_3_gram422_run0Rows.map Grid.ofRows
private theorem box27686_3_gram422_run0_eq : (box27686_3_gram420_right.bind (run row27686Orientation.signs 10 0x8162813282718261213032106175217375a17621)) = box27686_3_gram422_run0 := by decide +kernel

private theorem box27686_3_gram422_run : box27686_3_gram420_right.bind (run row27686Orientation.signs 10 0x8162813282718261213032106175217375a17621) = box27686_3_gram422_run0 :=
  box27686_3_gram422_run0_eq

def box27686_3_gram422 : Tree 12 := .close 10 0x8162813282718261213032106175217375a17621
private theorem box27686_3_gram422_checked : box27686_3_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram420_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram422_run (by decide +kernel)

def box27686_3_gram420 : Tree 12 := .split 56 0x82738173873287a182618173873287a182618173873287a18261862161a58273817387a1a62161a58173765387a1a621632161a5817387a1a62161a5817387a1a62161a5a62161a58173a6216152a2735273713287a175a1a37153712130321087a321736372713275a1a37121303210 1 7 (-42534325493465) box27686_3_gram421 box27686_3_gram422
private theorem box27686_3_gram420_checked : box27686_3_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram416_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram420_run box27686_3_gram420_left_eq box27686_3_gram420_right_eq box27686_3_gram421_checked box27686_3_gram422_checked

def box27686_3_gram416 : Tree 12 := .split 14 0x21737032213032102173213032102173213032102173213032102173 1 10 (86208089128671) box27686_3_gram417 box27686_3_gram420
private theorem box27686_3_gram416_checked : box27686_3_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram415_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram416_run box27686_3_gram416_left_eq box27686_3_gram416_right_eq box27686_3_gram417_checked box27686_3_gram420_checked

private def box27686_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram415_right.bind (run row27686Orientation.signs 14 0x2173213032102173213032102173321021303210a2732173a3713270))).map Grid.toRows)
private def box27686_3_gram423_run0 : Option (Grid 12) := box27686_3_gram423_run0Rows.map Grid.ofRows
private theorem box27686_3_gram423_run0_eq : (box27686_3_gram415_right.bind (run row27686Orientation.signs 14 0x2173213032102173213032102173321021303210a2732173a3713270)) = box27686_3_gram423_run0 := by decide +kernel

private theorem box27686_3_gram423_run : box27686_3_gram415_right.bind (run row27686Orientation.signs 14 0x2173213032102173213032102173321021303210a2732173a3713270) = box27686_3_gram423_run0 :=
  box27686_3_gram423_run0_eq

private def box27686_3_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram423_run0 0 0 1 7 (-38880622799190) false).map Grid.toRows)
private def box27686_3_gram423_left : Option (Grid 12) := box27686_3_gram423_leftRows.map Grid.ofRows
private theorem box27686_3_gram423_left_eq : splitChild? row27686Orientation.signs box27686_3_gram423_run0 0 0 1 7 (-38880622799190) false = box27686_3_gram423_left := by decide +kernel

private def box27686_3_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram423_run0 0 0 1 7 (-38880622799190) true).map Grid.toRows)
private def box27686_3_gram423_right : Option (Grid 12) := box27686_3_gram423_rightRows.map Grid.ofRows
private theorem box27686_3_gram423_right_eq : splitChild? row27686Orientation.signs box27686_3_gram423_run0 0 0 1 7 (-38880622799190) true = box27686_3_gram423_right := by decide +kernel

private def box27686_3_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram423_left.bind (run row27686Orientation.signs 18 0x321021303210217321303210217321303210217321303210217384714371703121303210))).map Grid.toRows)
private def box27686_3_gram424_run0 : Option (Grid 12) := box27686_3_gram424_run0Rows.map Grid.ofRows
private theorem box27686_3_gram424_run0_eq : (box27686_3_gram423_left.bind (run row27686Orientation.signs 18 0x321021303210217321303210217321303210217321303210217384714371703121303210)) = box27686_3_gram424_run0 := by decide +kernel

private theorem box27686_3_gram424_run : box27686_3_gram423_left.bind (run row27686Orientation.signs 18 0x321021303210217321303210217321303210217321303210217384714371703121303210) = box27686_3_gram424_run0 :=
  box27686_3_gram424_run0_eq

private def box27686_3_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram424_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram424_left : Option (Grid 12) := box27686_3_gram424_leftRows.map Grid.ofRows
private theorem box27686_3_gram424_left_eq : splitChild? row27686Orientation.signs box27686_3_gram424_run0 0 0 1 10 (86208089128671) false = box27686_3_gram424_left := by decide +kernel

private def box27686_3_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram424_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram424_right : Option (Grid 12) := box27686_3_gram424_rightRows.map Grid.ofRows
private theorem box27686_3_gram424_right_eq : splitChild? row27686Orientation.signs box27686_3_gram424_run0 0 0 1 10 (86208089128671) true = box27686_3_gram424_right := by decide +kernel

private def box27686_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram424_left.bind (run row27686Orientation.signs 29 0x817487a18490981081939173807387a18091903140319810917481939783439180919180981091749783807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_3_gram425_run0 : Option (Grid 12) := box27686_3_gram425_run0Rows.map Grid.ofRows
private theorem box27686_3_gram425_run0_eq : (box27686_3_gram424_left.bind (run row27686Orientation.signs 29 0x817487a18490981081939173807387a18091903140319810917481939783439180919180981091749783807387a1984084a78173807387a1a471)) = box27686_3_gram425_run0 := by decide +kernel

private theorem box27686_3_gram425_run : box27686_3_gram424_left.bind (run row27686Orientation.signs 29 0x817487a18490981081939173807387a18091903140319810917481939783439180919180981091749783807387a1984084a78173807387a1a471) = box27686_3_gram425_run0 :=
  box27686_3_gram425_run0_eq

def box27686_3_gram425 : Tree 12 := .close 29 0x817487a18490981081939173807387a18091903140319810917481939783439180919180981091749783807387a1984084a78173807387a1a471
private theorem box27686_3_gram425_checked : box27686_3_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram425_run (by decide +kernel)

private def box27686_3_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram424_right.bind (run row27686Orientation.signs 32 0x84738173807387a1917484939783817387a19840817387a18473817387a18493817387a198408173807387a19140817387a14031817387a1437184a743a7817387a175a1a471a371))).map Grid.toRows)
private def box27686_3_gram426_run0 : Option (Grid 12) := box27686_3_gram426_run0Rows.map Grid.ofRows
private theorem box27686_3_gram426_run0_eq : (box27686_3_gram424_right.bind (run row27686Orientation.signs 32 0x84738173807387a1917484939783817387a19840817387a18473817387a18493817387a198408173807387a19140817387a14031817387a1437184a743a7817387a175a1a471a371)) = box27686_3_gram426_run0 := by decide +kernel

private def box27686_3_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram426_run0.bind (run row27686Orientation.signs 4 0x84738173807387a1))).map Grid.toRows)
private def box27686_3_gram426_run32 : Option (Grid 12) := box27686_3_gram426_run32Rows.map Grid.ofRows
private theorem box27686_3_gram426_run32_eq : (box27686_3_gram426_run0.bind (run row27686Orientation.signs 4 0x84738173807387a1)) = box27686_3_gram426_run32 := by decide +kernel

private theorem box27686_3_gram426_run : box27686_3_gram424_right.bind (run row27686Orientation.signs 36 0x84738173807387a1917484939783817387a19840817387a18473817387a18493817387a198408173807387a19140817387a14031817387a1437184a743a7817387a175a1a471a371) = box27686_3_gram426_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x84738173807387a1917484939783817387a19840817387a18473817387a18493817387a198408173807387a19140817387a14031817387a1437184a743a7817387a175a1a471a371 box27686_3_gram426_run0_eq (box27686_3_gram426_run32_eq)

private def box27686_3_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram426_run32 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram426_left : Option (Grid 12) := box27686_3_gram426_leftRows.map Grid.ofRows
private theorem box27686_3_gram426_left_eq : splitChild? row27686Orientation.signs box27686_3_gram426_run32 0 0 3 7 (47006963527554) false = box27686_3_gram426_left := by decide +kernel

private def box27686_3_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram426_run32 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram426_right : Option (Grid 12) := box27686_3_gram426_rightRows.map Grid.ofRows
private theorem box27686_3_gram426_right_eq : splitChild? row27686Orientation.signs box27686_3_gram426_run32 0 0 3 7 (47006963527554) true = box27686_3_gram426_right := by decide +kernel

private def box27686_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram426_left.bind (run row27686Orientation.signs 32 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481a971874190318490213098103210917497838473527391738173217380736372703287a180914031213098103210917497838173217387a1a371537143719840))).map Grid.toRows)
private def box27686_3_gram427_run0 : Option (Grid 12) := box27686_3_gram427_run0Rows.map Grid.ofRows
private theorem box27686_3_gram427_run0_eq : (box27686_3_gram426_left.bind (run row27686Orientation.signs 32 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481a971874190318490213098103210917497838473527391738173217380736372703287a180914031213098103210917497838173217387a1a371537143719840)) = box27686_3_gram427_run0 := by decide +kernel

private def box27686_3_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram427_run0.bind (run row27686Orientation.signs 32 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481))).map Grid.toRows)
private def box27686_3_gram427_run32 : Option (Grid 12) := box27686_3_gram427_run32Rows.map Grid.ofRows
private theorem box27686_3_gram427_run32_eq : (box27686_3_gram427_run0.bind (run row27686Orientation.signs 32 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481)) = box27686_3_gram427_run32 := by decide +kernel

private def box27686_3_gram427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram427_run32.bind (run row27686Orientation.signs 27 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a27391738173217380737653))).map Grid.toRows)
private def box27686_3_gram427_run64 : Option (Grid 12) := box27686_3_gram427_run64Rows.map Grid.ofRows
private theorem box27686_3_gram427_run64_eq : (box27686_3_gram427_run32.bind (run row27686Orientation.signs 27 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a27391738173217380737653)) = box27686_3_gram427_run64 := by decide +kernel

private theorem box27686_3_gram427_run : box27686_3_gram426_left.bind (run row27686Orientation.signs 91 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481a971874190318490213098103210917497838473527391738173217380736372703287a180914031213098103210917497838173217387a1a371537143719840) = box27686_3_gram427_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481a971874190318490213098103210917497838473527391738173217380736372703287a180914031213098103210917497838173217387a1a371537143719840 box27686_3_gram427_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481 box27686_3_gram427_run32_eq (box27686_3_gram427_run64_eq))

def box27686_3_gram427 : Tree 12 := .close 91 0x96a1a691a9819671a961a65176519731a62121309810321061a996b861a5a6857194a974917497838573a273917381732173807376536352703287a18091a981a48187419731a62186218490823021309810321061a5917481939783a27382735273917321738073a6536352703287a184a18091a481a971874190318490213098103210917497838473527391738173217380736372703287a180914031213098103210917497838173217387a1a371537143719840
private theorem box27686_3_gram427_checked : box27686_3_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram427_run (by decide +kernel)

private def box27686_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram426_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a18091847187419031849098103210b398917481939783847391732173807387a1903198109174819397839173807387a14031981091749783817380739871437197317031))).map Grid.toRows)
private def box27686_3_gram428_run0 : Option (Grid 12) := box27686_3_gram428_run0Rows.map Grid.ofRows
private theorem box27686_3_gram428_run0_eq : (box27686_3_gram426_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a18091847187419031849098103210b398917481939783847391732173807387a1903198109174819397839173807387a14031981091749783817380739871437197317031)) = box27686_3_gram428_run0 := by decide +kernel

private def box27686_3_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram428_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a180918471))).map Grid.toRows)
private def box27686_3_gram428_run32 : Option (Grid 12) := box27686_3_gram428_run32Rows.map Grid.ofRows
private theorem box27686_3_gram428_run32_eq : (box27686_3_gram428_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a180918471)) = box27686_3_gram428_run32 := by decide +kernel

private def box27686_3_gram428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram428_run32.bind (run row27686Orientation.signs 20 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174))).map Grid.toRows)
private def box27686_3_gram428_run64 : Option (Grid 12) := box27686_3_gram428_run64Rows.map Grid.ofRows
private theorem box27686_3_gram428_run64_eq : (box27686_3_gram428_run32.bind (run row27686Orientation.signs 20 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174)) = box27686_3_gram428_run64 := by decide +kernel

private theorem box27686_3_gram428_run : box27686_3_gram426_right.bind (run row27686Orientation.signs 84 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a18091847187419031849098103210b398917481939783847391732173807387a1903198109174819397839173807387a14031981091749783817380739871437197317031) = box27686_3_gram428_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a18091847187419031849098103210b398917481939783847391732173807387a1903198109174819397839173807387a14031981091749783817380739871437197317031 box27686_3_gram428_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a180918471 box27686_3_gram428_run32_eq (box27686_3_gram428_run64_eq))

def box27686_3_gram428 : Tree 12 := .close 84 0xb265b573b2735273b753b56275a1b2a1ba81b78153718741849021303210b398b1987194b1849174819397839873a273527391732173807387a175a1a371537187419731903170318490213098103210b79471949174b1938193978391732173807387a18091847187419031849098103210b398917481939783847391732173807387a1903198109174819397839173807387a14031981091749783817380739871437197317031
private theorem box27686_3_gram428_checked : box27686_3_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram428_run (by decide +kernel)

def box27686_3_gram426 : Tree 12 := .split 36 0x84738173807387a1917484939783817387a19840817387a18473817387a18493817387a198408173807387a19140817387a14031817387a1437184a743a7817387a175a1a471a371 3 7 (47006963527554) box27686_3_gram427 box27686_3_gram428
private theorem box27686_3_gram426_checked : box27686_3_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram424_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram426_run box27686_3_gram426_left_eq box27686_3_gram426_right_eq box27686_3_gram427_checked box27686_3_gram428_checked

def box27686_3_gram424 : Tree 12 := .split 18 0x321021303210217321303210217321303210217321303210217384714371703121303210 1 10 (86208089128671) box27686_3_gram425 box27686_3_gram426
private theorem box27686_3_gram424_checked : box27686_3_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram423_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram424_run box27686_3_gram424_left_eq box27686_3_gram424_right_eq box27686_3_gram425_checked box27686_3_gram426_checked

private def box27686_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram423_right.bind (run row27686Orientation.signs 11 0x213032102130321021736372537121303210217375a1))).map Grid.toRows)
private def box27686_3_gram429_run0 : Option (Grid 12) := box27686_3_gram429_run0Rows.map Grid.ofRows
private theorem box27686_3_gram429_run0_eq : (box27686_3_gram423_right.bind (run row27686Orientation.signs 11 0x213032102130321021736372537121303210217375a1)) = box27686_3_gram429_run0 := by decide +kernel

private theorem box27686_3_gram429_run : box27686_3_gram423_right.bind (run row27686Orientation.signs 11 0x213032102130321021736372537121303210217375a1) = box27686_3_gram429_run0 :=
  box27686_3_gram429_run0_eq

private def box27686_3_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram429_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram429_left : Option (Grid 12) := box27686_3_gram429_leftRows.map Grid.ofRows
private theorem box27686_3_gram429_left_eq : splitChild? row27686Orientation.signs box27686_3_gram429_run0 0 0 1 10 (86208089128671) false = box27686_3_gram429_left := by decide +kernel

private def box27686_3_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram429_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram429_right : Option (Grid 12) := box27686_3_gram429_rightRows.map Grid.ofRows
private theorem box27686_3_gram429_right_eq : splitChild? row27686Orientation.signs box27686_3_gram429_run0 0 0 1 10 (86208089128671) true = box27686_3_gram429_right := by decide +kernel

private def box27686_3_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram429_left.bind (run row27686Orientation.signs 32 0x6031602121303210638761872186617582658273817352637632867185717621632163a861a5a685857387a18571a621862186a561a58573827352738173a6537653635287a153715273817387a175a1a371a271))).map Grid.toRows)
private def box27686_3_gram430_run0 : Option (Grid 12) := box27686_3_gram430_run0Rows.map Grid.ofRows
private theorem box27686_3_gram430_run0_eq : (box27686_3_gram429_left.bind (run row27686Orientation.signs 32 0x6031602121303210638761872186617582658273817352637632867185717621632163a861a5a685857387a18571a621862186a561a58573827352738173a6537653635287a153715273817387a175a1a371a271)) = box27686_3_gram430_run0 := by decide +kernel

private def box27686_3_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram430_run0.bind (run row27686Orientation.signs 10 0x6031602121303210638761872186617582658273))).map Grid.toRows)
private def box27686_3_gram430_run32 : Option (Grid 12) := box27686_3_gram430_run32Rows.map Grid.ofRows
private theorem box27686_3_gram430_run32_eq : (box27686_3_gram430_run0.bind (run row27686Orientation.signs 10 0x6031602121303210638761872186617582658273)) = box27686_3_gram430_run32 := by decide +kernel

private theorem box27686_3_gram430_run : box27686_3_gram429_left.bind (run row27686Orientation.signs 42 0x6031602121303210638761872186617582658273817352637632867185717621632163a861a5a685857387a18571a621862186a561a58573827352738173a6537653635287a153715273817387a175a1a371a271) = box27686_3_gram430_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6031602121303210638761872186617582658273817352637632867185717621632163a861a5a685857387a18571a621862186a561a58573827352738173a6537653635287a153715273817387a175a1a371a271 box27686_3_gram430_run0_eq (box27686_3_gram430_run32_eq)

def box27686_3_gram430 : Tree 12 := .close 42 0x6031602121303210638761872186617582658273817352637632867185717621632163a861a5a685857387a18571a621862186a561a58573827352738173a6537653635287a153715273817387a175a1a371a271
private theorem box27686_3_gram430_checked : box27686_3_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram430_run (by decide +kernel)

private def box27686_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram429_right.bind (run row27686Orientation.signs 28 0x8162813282613210618721866175867182618621762161a58273817376a287a1a62161a58173a653635287a1a2735273817387a175a1a371))).map Grid.toRows)
private def box27686_3_gram431_run0 : Option (Grid 12) := box27686_3_gram431_run0Rows.map Grid.ofRows
private theorem box27686_3_gram431_run0_eq : (box27686_3_gram429_right.bind (run row27686Orientation.signs 28 0x8162813282613210618721866175867182618621762161a58273817376a287a1a62161a58173a653635287a1a2735273817387a175a1a371)) = box27686_3_gram431_run0 := by decide +kernel

private theorem box27686_3_gram431_run : box27686_3_gram429_right.bind (run row27686Orientation.signs 28 0x8162813282613210618721866175867182618621762161a58273817376a287a1a62161a58173a653635287a1a2735273817387a175a1a371) = box27686_3_gram431_run0 :=
  box27686_3_gram431_run0_eq

def box27686_3_gram431 : Tree 12 := .close 28 0x8162813282613210618721866175867182618621762161a58273817376a287a1a62161a58173a653635287a1a2735273817387a175a1a371
private theorem box27686_3_gram431_checked : box27686_3_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram429_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram431_run (by decide +kernel)

def box27686_3_gram429 : Tree 12 := .split 11 0x213032102130321021736372537121303210217375a1 1 10 (86208089128671) box27686_3_gram430 box27686_3_gram431
private theorem box27686_3_gram429_checked : box27686_3_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram423_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram429_run box27686_3_gram429_left_eq box27686_3_gram429_right_eq box27686_3_gram430_checked box27686_3_gram431_checked

def box27686_3_gram423 : Tree 12 := .split 14 0x2173213032102173213032102173321021303210a2732173a3713270 1 7 (-38880622799190) box27686_3_gram424 box27686_3_gram429
private theorem box27686_3_gram423_checked : box27686_3_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram423_run box27686_3_gram423_left_eq box27686_3_gram423_right_eq box27686_3_gram424_checked box27686_3_gram429_checked

def box27686_3_gram415 : Tree 12 := .split 0 0x0 3 7 (34890056494875) box27686_3_gram416 box27686_3_gram423
theorem box27686_3_gram415_checked : box27686_3_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram407_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram415_run box27686_3_gram415_left_eq box27686_3_gram415_right_eq box27686_3_gram416_checked box27686_3_gram423_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
