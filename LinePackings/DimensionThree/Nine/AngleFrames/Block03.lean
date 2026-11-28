module

public import LinePackings.Geometry.Gram.RankThreeFrameReplay
public import LinePackings.DimensionThree.Nine.FrameCertificates
public import LinePackings.DimensionThree.Nine.GroundedCases

/-! # Signed angular contractions and candidate-frame checks -/

@[expose] public section
namespace LinePackings.NineAngleFrames.Block03
open RankThreeGram Census

abbrev entry := NineGroundedCases.entry
def bounds : ScaledIntervals.Bounds := (177329235327713,188408934835975)

def acceptsFrame (f : Bool) (p : FrameRelabel 9) := NineFrameCertificate.check p f

def case166 : FrameProof 9 where
  edges := 0xa10021012419014145
  sides := 0x4184700000122041000000000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,16,16,8,2⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,17,17,14,0⟩,⟨1,13,14,6,0⟩,⟨12,11,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,14,7,15,1⟩,⟨5,4,5,1,3⟩,⟨9,15,10,12,4⟩,⟨17,10,9,11,5⟩]
  tree := .box (.close 3 0x403140212130)
  cuts := [
    .sector ⟨10, [8, 15, 7, 12, 4], 2⟩,
    .fan ⟨12,4,10,7⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case166_valid : case166.Valid acceptsFrame (entry ⟨166,by decide⟩) bounds := by
  decide +kernel

def case167 : FrameProof 9 where
  edges := 0x290049000409014145
  sides := 0xe82244184700000122041404404000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,11,11,16,2⟩,⟨6,12,16,8,2⟩,⟨8,5,15,7,1⟩,⟨8,7,7,10,3⟩,⟨8,9,10,4,7⟩,⟨1,13,12,14,0⟩,⟨10,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  tree := .box (.close 19 0x4031432031202143403232412130432032414031432032414031213043203210214340312130)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨10, [4, 7, 17], 1⟩,
    .sector ⟨14, [6, 12, 9], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case167_valid : case167.Valid acceptsFrame (entry ⟨167,by decide⟩) bounds := by
  decide +kernel

def case168 : FrameProof 9 where
  edges := 0xa90049000409014145
  sides := 0xe82244184700000122041404404000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,11,11,16,2⟩,⟨6,12,16,8,2⟩,⟨8,5,15,7,1⟩,⟨8,7,7,10,3⟩,⟨8,9,10,4,7⟩,⟨1,14,12,14,0⟩,⟨10,13,14,9,5⟩,⟨10,4,9,5,1⟩,⟨11,15,13,16,5⟩,⟨5,3,1,7,3⟩]
  tree := .box (.close 18 0x403143202064406260424032324140312130432032414031432032106054214340312130)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 8, 10, 12], 3⟩,
    .sector ⟨4, [8, 10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 11, 2], 2⟩,
    .sector ⟨10, [4, 7, 17], 1⟩,
    .sector ⟨14, [6, 12, 17, 9], 3⟩,
    .sector ⟨16, [8, 11, 13, 15], 1⟩,
    .sector ⟨16, [11, 13, 15, 8], 1⟩,
    .fan ⟨16,13,15,8⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case168_valid : case168.Valid acceptsFrame (entry ⟨168,by decide⟩) bounds := by
  decide +kernel

def case170 : FrameProof 9 where
  edges := 0x890049010409014145
  sides := 0x4cc20800000000000000000000000000000000000000000000000000000000000000000000000000000000000e82244184700000122041404404408010000003100244600c00000
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,15,11,16,2⟩,⟨6,12,16,8,2⟩,⟨8,5,15,7,1⟩,⟨8,7,7,10,3⟩,⟨8,9,10,4,7⟩,⟨1,14,12,14,0⟩,⟨10,11,5,11,6⟩,⟨10,13,14,9,5⟩,⟨10,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  tree := .box (.close 11 0x30414062604264324032324121304320328560544031)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 8, 10, 12], 1⟩,
    .sector ⟨4, [0, 8, 10, 12], 2⟩,
    .sector ⟨4, [0, 8, 10, 12], 3⟩,
    .sector ⟨4, [8, 10, 12, 0], 1⟩,
    .sector ⟨4, [8, 10, 12, 0], 2⟩,
    .sector ⟨6, [0, 14, 11, 2], 2⟩,
    .sector ⟨10, [4, 7, 17, 12], 2⟩,
    .sector ⟨10, [7, 17, 12, 4], 2⟩,
    .sector ⟨14, [6, 12, 17, 9], 2⟩,
    .sector ⟨14, [6, 12, 17, 9], 3⟩,
    .sector ⟨14, [12, 17, 9, 6], 2⟩,
    .sector ⟨16, [8, 11, 15], 1⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case170_valid : case170.Valid acceptsFrame (entry ⟨170,by decide⟩) bounds := by
  decide +kernel

def case171 : FrameProof 9 where
  edges := 0xa10009010409014145
  sides := 0x1f043433a2200000000000000000000000000000000062c20800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd0900000000000000000000000000000000000000000000000000000000000006288a0000000000000000000000000000000004cc208000000000000000000000000000000000000000000000000048a3a40000000000000000000000000000e82244184700000122041404404000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,12,16,8,2⟩,⟨8,7,7,10,3⟩,⟨8,9,10,4,7⟩,⟨1,13,17,14,0⟩,⟨10,4,9,5,1⟩,⟨5,3,1,7,3⟩]
  tree := .box (.close 15 0x847383626352324121304320837432414031213043203210214340312130)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨8, [16, 15, 4, 2], 2⟩,
    .sector ⟨10, [4, 7, 12], 1⟩,
    .sector ⟨10, [7, 12, 4], 1⟩,
    .sector ⟨14, [6, 17, 9], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case171_valid : case171.Valid acceptsFrame (entry ⟨171,by decide⟩) bounds := by
  decide +kernel

def case173 : FrameProof 9 where
  edges := 0xa10029010409014145
  sides := 0x4184700000122041000000408010000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,14,16,8,2⟩,⟨8,13,15,10,4⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,15,17,14,0⟩,⟨12,10,14,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 3 0x304140212130)
  cuts := [
    .sector ⟨10, [4, 15, 7, 12], 2⟩,
    .sector ⟨14, [6, 17, 9, 11], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case173_valid : case173.Valid acceptsFrame (entry ⟨173,by decide⟩) bounds := by
  decide +kernel

def case174 : FrameProof 9 where
  edges := 0xa10009010419014145
  sides := 0x3100200000020801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,14,16,8,2⟩,⟨8,13,8,10,4⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,15,17,14,0⟩,⟨12,10,9,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 1 0x3120)
  cuts := [
    .sector ⟨8, [2, 16, 15, 10, 4], 4⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case174_valid : case174.Valid acceptsFrame (entry ⟨174,by decide⟩) bounds := by
  decide +kernel

def case175 : FrameProof 9 where
  edges := 0xa10029010419014145
  sides := 0x3100200000020801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,15,16,8,2⟩,⟨8,14,8,10,4⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,17,17,14,0⟩,⟨12,16,14,11,6⟩,⟨11,10,11,5,9⟩,⟨5,3,1,7,3⟩,⟨5,13,7,15,1⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 1 0x3120)
  cuts := [
    .sector ⟨8, [2, 16, 15, 10, 4], 4⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case175_valid : case175.Valid acceptsFrame (entry ⟨175,by decide⟩) bounds := by
  decide +kernel

def case176 : FrameProof 9 where
  edges := 0xa10021002411014145
  sides := 0x33a2208e88800000000000000000000013458262c208000000000000000000000000000000000000004c881c000000000000000000000000000000000000000000000000000000000000000000000000000000000010a7b4000005ea228000000000000000000000000000000001219c2000000000000000000000000000000000000000000000000000000000000000000000000000004cc20800000000000000000000000000000000052089000000000000ea2280000000000000000000000000000000004184700000122041404404408010000003100244600c00000
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,12,16,8,2⟩,⟨8,9,10,4,7⟩,⟨1,7,12,17,0⟩,⟨1,13,17,14,0⟩,⟨11,10,11,5,6⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 28 0x7543745243525342324121304320427572547483837232414031213043207254748383627452725132414031214021304320328640314320)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [14, 13, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 10, 4], 2⟩,
    .sector ⟨8, [16, 10, 4, 2], 2⟩,
    .sector ⟨10, [4, 8, 15], 2⟩,
    .sector ⟨12, [4, 7, 17], 1⟩,
    .sector ⟨14, [6, 17, 11], 1⟩,
    .sector ⟨14, [6, 17, 11], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case176_valid : case176.Valid acceptsFrame (entry ⟨176,by decide⟩) bounds := by
  decide +kernel

def case177 : FrameProof 9 where
  edges := 0xa10021012411014145
  sides := 0x4184700000122041404404000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,14,16,8,2⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,15,17,14,0⟩,⟨12,11,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,13,7,15,1⟩,⟨5,4,5,1,3⟩,⟨15,10,9,11,5⟩]
  tree := .box (.close 6 0x324143204031402121304320)
  cuts := [
    .sector ⟨12, [4, 10, 7, 17], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case177_valid : case177.Valid acceptsFrame (entry ⟨177,by decide⟩) bounds := by
  decide +kernel

def case178 : FrameProof 9 where
  edges := 0xa50021002411014145
  sides := 0x0
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,12,16,8,2⟩,⟨8,9,10,4,7⟩,⟨1,7,12,17,0⟩,⟨1,15,17,14,0⟩,⟨11,10,11,5,6⟩,⟨5,3,1,7,3⟩,⟨5,14,15,16,1⟩,⟨5,4,5,1,3⟩,⟨7,13,9,17,3⟩]
  tree := .box (.close 2 0x65716520)
  cuts := [
    .sector ⟨4, [0, 8, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 13, 2], 2⟩,
    .sector ⟨6, [14, 13, 2, 0], 1⟩,
    .sector ⟨6, [14, 13, 2, 0], 2⟩,
    .sector ⟨6, [13, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 16, 10, 4], 2⟩,
    .sector ⟨16, [13, 15, 10, 8], 1⟩,
    .sector ⟨16, [13, 15, 10, 8], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case178_valid : case178.Valid acceptsFrame (entry ⟨178,by decide⟩) bounds := by
  decide +kernel

def case179 : FrameProof 9 where
  edges := 0x2500a1002411014145
  sides := 0x3100244600c00000
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,13,2⟩,⟨6,5,13,16,1⟩,⟨6,14,16,8,2⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,15,17,11,0⟩,⟨1,11,11,14,0⟩,⟨5,3,1,7,3⟩,⟨5,13,7,15,1⟩,⟨5,4,5,1,3⟩,⟨15,10,9,11,5⟩]
  tree := .box (.close 2 0x87212130)
  cuts := [
    .sector ⟨6, [14, 13, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 10, 4], 1⟩,
    .sector ⟨8, [2, 16, 10, 4], 3⟩,
    .sector ⟨12, [4, 15, 7, 17], 2⟩,
    .sector ⟨12, [15, 7, 17, 4], 2⟩,
    .fan ⟨10,4,8,16⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case179_valid : case179.Valid acceptsFrame (entry ⟨179,by decide⟩) bounds := by
  decide +kernel

def case180 : FrameProof 9 where
  edges := 0xa10029010411014145
  sides := 0x3100200000020801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,14,14,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,13,16,8,2⟩,⟨8,12,8,10,4⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨1,15,17,14,0⟩,⟨14,10,9,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 1 0x3120)
  cuts := [
    .sector ⟨8, [2, 16, 15, 10, 4], 4⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case180_valid : case180.Valid acceptsFrame (entry ⟨180,by decide⟩) bounds := by
  decide +kernel

def case184 : FrameProof 9 where
  edges := 0xa10021010411014145
  sides := 0x1438c700000000000000001219c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005208916241c000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,8,8,4,0⟩,⟨0,1,4,0,2⟩,⟨6,13,14,11,2⟩,⟨6,11,11,13,2⟩,⟨6,5,13,16,1⟩,⟨6,12,16,8,2⟩,⟨8,9,10,4,8⟩,⟨1,7,12,17,0⟩,⟨13,10,9,11,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  tree := .box (.close 4 0x4273321021542130)
  cuts := [
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨8, [2, 16, 10, 4], 2⟩,
    .sector ⟨10, [4, 8, 15, 12], 2⟩,
    .sector ⟨10, [8, 15, 12, 4], 1⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case184_valid : case184.Valid acceptsFrame (entry ⟨184,by decide⟩) bounds := by
  decide +kernel

def case188 : FrameProof 9 where
  edges := 0x250064021001024145
  sides := 0x3322208c88800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048660861847000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,5,8,16,0⟩,⟨0,11,16,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,13,12,14,2⟩,⟨6,9,14,8,2⟩,⟨5,3,1,7,3⟩,⟨5,7,7,13,1⟩,⟨5,4,5,1,3⟩,⟨11,10,13,10,15⟩,⟨1,12,17,12,0⟩]
  tree := .box (.close 14 0x21838263836281328321213032103287216382536182836283213210)
  cuts := [
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [12, 2, 0], 1⟩,
    .sector ⟨8, [2, 14, 5, 16], 2⟩,
    .sector ⟨8, [2, 14, 5, 16], 3⟩,
    .sector ⟨8, [14, 5, 16, 2], 1⟩,
    .sector ⟨8, [5, 16, 2, 14], 1⟩,
    .sector ⟨10, [4, 16, 13, 15], 1⟩,
    .sector ⟨10, [4, 16, 13, 15], 2⟩,
    .sector ⟨12, [6, 17, 11, 14], 1⟩,
    .sector ⟨12, [6, 17, 11, 14], 2⟩,
    .sector ⟨12, [6, 17, 11, 14], 3⟩,
    .fan ⟨12,17,11,14⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case188_valid : case188.Valid acceptsFrame (entry ⟨188,by decide⟩) bounds := by
  decide +kernel

def case190 : FrameProof 9 where
  edges := 0xa50021009001024145
  sides := 0x7c14d00000000000000000000000000000000000000000000000000000000000000000000000122a0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b71c5b8c700000000000000001438c75c829c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c559c0000000000000000000000000000c92080000012030922041000000408010000003100244600c20801
  joins := [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,16,0⟩,⟨0,12,16,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,13,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,8,1⟩,⟨10,9,13,16,7⟩,⟨7,3,7,3,1⟩,⟨1,11,9,12,0⟩]
  tree := .box (.close 23 0x43104375407554737043402153402130436553743274548383724072835253407285436553745074724340213210)
  cuts := [
    .sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 9], 1⟩,
    .sector ⟨4, [10, 9, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 2], 2⟩,
    .sector ⟨8, [2, 5, 13, 16], 1⟩,
    .sector ⟨8, [5, 13, 16, 2], 2⟩,
    .sector ⟨12, [6, 9, 17], 1⟩,
    .sector ⟨12, [6, 9, 17], 2⟩,
    .sector ⟨16, [8, 13, 15, 10], 2⟩,
    .sector ⟨16, [8, 13, 15, 10], 3⟩,
    .sector ⟨16, [13, 15, 10, 8], 2⟩]
  placements := []

set_option maxRecDepth 32000 in
theorem case190_valid : case190.Valid acceptsFrame (entry ⟨190,by decide⟩) bounds := by
  decide +kernel

def rows : List (CheckedFrameProof entry acceptsFrame bounds) := [
  ⟨⟨166,by decide⟩,case166,case166_valid⟩,
  ⟨⟨167,by decide⟩,case167,case167_valid⟩,
  ⟨⟨168,by decide⟩,case168,case168_valid⟩,
  ⟨⟨170,by decide⟩,case170,case170_valid⟩,
  ⟨⟨171,by decide⟩,case171,case171_valid⟩,
  ⟨⟨173,by decide⟩,case173,case173_valid⟩,
  ⟨⟨174,by decide⟩,case174,case174_valid⟩,
  ⟨⟨175,by decide⟩,case175,case175_valid⟩,
  ⟨⟨176,by decide⟩,case176,case176_valid⟩,
  ⟨⟨177,by decide⟩,case177,case177_valid⟩,
  ⟨⟨178,by decide⟩,case178,case178_valid⟩,
  ⟨⟨179,by decide⟩,case179,case179_valid⟩,
  ⟨⟨180,by decide⟩,case180,case180_valid⟩,
  ⟨⟨184,by decide⟩,case184,case184_valid⟩,
  ⟨⟨188,by decide⟩,case188,case188_valid⟩,
  ⟨⟨190,by decide⟩,case190,case190_valid⟩]

def indices := rows.map (fun row => row.index.val)

end LinePackings.NineAngleFrames.Block03
