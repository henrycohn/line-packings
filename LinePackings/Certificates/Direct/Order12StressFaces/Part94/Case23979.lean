module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Box07

/-! # Ordered-face row 23979

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23979 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box23979_0) (box23979_1)) (.split (208221114021707) (.split (207482242207841) (box23979_2) (box23979_3)) (.split (208959985835573) (.split (208590549928640) (box23979_4) (box23979_5)) (.split (209329421742506) (box23979_6) (box23979_7))))

theorem tree23979_checked : tree23979.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23979_0_checked box23979_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23979_2_checked box23979_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23979_4_checked box23979_5_checked) (CoherenceTree.withAngles_split_of box23979_6_checked box23979_7_checked))))

def case23979 : FaceCase 12 Order12.bounds tab12 where
  index := 23979
  code := ⟨"12 bcd,adef,afgh,aijb,bklf,begc,cfIJ,cKL,dLG,dGk,ejH,eHI",12,0xa0401204002040204000410411404145,[0x228404,0xd0bb8806,0x8c03,0x1c613,0x1aca14,0xafb44e16,0x8a48c25,0x29023,0x79d5235,0x25633,0x31443,0xeacd845,0x2da53,0xd951e55,0x936064,0x8b2674,0xb3e884,0xa646c85,0x17835695,0xabae94]⟩
  orientation := row23979Orientation
  cuts := row23979Cuts
  tree := tree23979
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
