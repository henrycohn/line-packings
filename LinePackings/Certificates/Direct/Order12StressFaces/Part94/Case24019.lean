module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24019Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24019Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24019Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24019Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24019Box04

/-! # Ordered-face row 24019

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree24019 : CoherenceTree 12 := .split (206743370393976) (box24019_0) (.split (208221114021707) (box24019_1) (.split (208959985835573) (box24019_2) (.split (209329421742506) (box24019_3) (box24019_4))))

theorem tree24019_checked : tree24019.withAngles row24019Pattern row24019Orientation.signs row24019Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box24019_0_checked (CoherenceTree.withAngles_split_of box24019_1_checked (CoherenceTree.withAngles_split_of box24019_2_checked (CoherenceTree.withAngles_split_of box24019_3_checked box24019_4_checked))))

def case24019 : FaceCase 12 Order12.bounds tab12 where
  index := 24019
  code := ⟨"12 bcd,adef,afgh,aijb,bklf,begc,cflJ,cKi,dhL,dGk,ejH,eIg",12,0x84401204002040404000410411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0x31443,0xeacd845,0x2da53,0xd951e55,0x126de065,0x11b32675,0x168be885,0x532c84,0xbb5694,0x15742e95]⟩
  orientation := row24019Orientation
  cuts := row24019Cuts
  tree := tree24019
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24019_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
