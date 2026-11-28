module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case24900 : FaceCase 12 Order12.bounds tab12 where
  index := 24900
  code := ⟨"12 bcd,adef,afghi,ajeb,bdkl,bgc,cflh,cglJ,cJK,dHI,eIl,ekhg",12,0x414400804028040001040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0x8a46465,0x13855275,0x5a883,0x56e93,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨22, [8, 20, 14, 12], 2⟩,
    .fan ⟨4,10,12,14⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 2 0x50435470)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25225 : FaceCase 12 Order12.bounds tab12 where
  index := 25225
  code := ⟨"12 bcd,adef,afghi,ajkeb,bdkIl,bgc,cflh,cglJ,cKE,dHk,djIe,ehg",12,0x14401805008040021040410401444145,[0x228404,0x349f74c0808,0x8c03,0x1c613,0x1aca14,0x2c51674ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x10acdc45,0x2da53,0x35e53,0xf952255,0x52463,0x22863,0x55273,0x4ea73,0x46883,0x56093,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨16, [4, 21, 9], 2⟩,
    .sector ⟨22, [8, 14, 12], 1⟩,
    .sector ⟨22, [8, 14, 12], 2⟩,
    .fan ⟨2,0,6,8⟩]
  tree := .box (.close 3 0x746074206420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25231 : FaceCase 12 Order12.bounds tab12 where
  index := 25231
  code := ⟨"12 bcd,adef,afghi,ajkeb,bdkl,bgc,cflJh,cgJi,chK,dGH,dIle,ekg",12,0x40440080500a040401040410401444145,[0x228404,0x349b7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69664ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x41c43,0x2da53,0x35e53,0x3e253,0x148be465,0x22863,0x55273,0x13742a75,0x5a883,0x56e93,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 2⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 1⟩,
    .sector ⟨18, [6, 13, 15], 1⟩,
    .sector ⟨22, [8, 20, 12], 2⟩,
    .sector ⟨22, [20, 12, 8], 1⟩,
    .fan ⟨2,0,6,8⟩]
  tree := .box (.close 3 0xa960a6406430)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25232 : FaceCase 12 Order12.bounds tab12 where
  index := 25232
  code := ⟨"12 bcd,adef,afghi,ajkeb,bdkl,bgc,cflh,cglJ,cJK,dHI,dIle,ekhg",12,0x414400805028040001040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0xa46464,0x22863,0x55273,0x9c2a74,0x5a883,0x56e93,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 2⟩,
    .sector ⟨20, [17, 22, 8, 6], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 1 0x9840)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25234 : FaceCase 12 Order12.bounds tab12 where
  index := 25234
  code := ⟨"12 bcd,adef,afghi,ajkeb,bdl,bgc,cflJh,cgJi,chK,dGH,dIl,ekg",12,0x40440080100a040401040410401444145,[0x228404,0x349b7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69664ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x41c43,0x2da53,0x35e53,0x3e253,0x148be465,0x45a864,0xadd274,0x13742a75,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 2⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 1⟩,
    .sector ⟨6, [20, 8, 2, 0, 18], 1⟩,
    .sector ⟨18, [6, 13, 15], 1⟩,
    .sector ⟨22, [8, 20, 12], 2⟩,
    .sector ⟨22, [20, 12, 8], 1⟩,
    .fan ⟨2,0,6,8⟩]
  tree := .box (.close 3 0xa960a6406430)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25235 : FaceCase 12 Order12.bounds tab12 where
  index := 25235
  code := ⟨"12 bcd,adef,afghi,ajkeb,bdl,bgc,cflh,cglJ,cJK,dHI,dIl,ekhg",12,0x414400801028040001040410401444145,[0x228404,0x349f7ac0808,0x8c03,0x1c613,0x1aca14,0x2c69674ce18,0x20c23,0xa659025,0x1d233,0x9bb5635,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0xa46464,0x45a864,0xadd274,0x9c2a74,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 2⟩,
    .sector ⟨16, [4, 19, 21], 2⟩,
    .sector ⟨22, [8, 20, 14, 12], 1⟩,
    .sector ⟨22, [8, 20, 14, 12], 2⟩,
    .sector ⟨22, [20, 14, 12, 8], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 5 0xa4707450a7405430a720)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25337 : FaceCase 12 Order12.bounds tab12 where
  index := 25337
  code := ⟨"12 bcd,adef,agh,ahieb,bdiG,bGjk,cEFJl,cld,dKe,fGLk,fjI,gJh",12,0x214001810002400014001428400444145,[0x23131a28408,0x338804,0x8c03,0x1c613,0x1aeb0434a18,0x2bce14,0x20c23,0x535024,0x1d233,0x4b1634,0x759844,0x6dde54,0x2159d9c66,0x22063,0x45273,0x1f7952276,0x49aa3,0x524a3,0x326b3,0x4eab3,0x5a6c3,0x4aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 13, 18, 20], 2⟩,
    .sector ⟨12, [4, 9, 11, 19, 22], 1⟩,
    .sector ⟨12, [4, 9, 11, 19, 22], 2⟩,
    .sector ⟨12, [4, 9, 11, 19, 22], 3⟩,
    .sector ⟨12, [9, 11, 19, 22, 4], 2⟩,
    .sector ⟨22, [19, 14, 12], 1⟩,
    .fan ⟨2,0,6,8⟩]
  tree := .box (.close 9 0x219592749174217474919471974174212140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25448 : FaceCase 12 Order12.bounds tab12 where
  index := 25448
  code := ⟨"12 bcd,adef,agh,ahieb,bdif,bejg,cfk,ckJd,dle,flH,gLh,iKj",12,0x940000140008400014001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x751844,0x6d5e54,0x85aad5cdc68,0x22063,0x45273,0x7c94ca5e278,0xa95a085,0x11bcd695,0x9de8e4,0xada4f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨8, [16, 10, 2, 6], 1⟩,
    .sector ⟨10, [8, 18, 12, 2], 2⟩,
    .sector ⟨12, [10, 20, 4], 1⟩,
    .sector ⟨14, [20, 19, 6, 4], 2⟩,
    .sector ⟨18, [10, 22, 15], 2⟩,
    .sector ⟨20, [12, 23, 14], 2⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 7 0x41757465715475a3758385418531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25601 : FaceCase 12 Order12.bounds tab12 where
  index := 25601
  code := ⟨"12 bcd,adef,agh,ahieb,bdijf,beg,cfjk,cld,dKe,eLg,gLI,hJK",12,0xa10000840001100014001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a698d1848,0x6d60895de58,0x10ad9c65,0x22063,0x45273,0xfbd2275,0x532484,0x9b5694,0xa5e4c4,0x9daad4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 10], 3⟩,
    .sector ⟨8, [6, 16, 18, 10, 2], 2⟩,
    .sector ⟨8, [16, 18, 10, 2, 6], 1⟩,
    .sector ⟨8, [16, 18, 10, 2, 6], 2⟩,
    .sector ⟨12, [4, 10, 18, 20], 1⟩,
    .sector ⟨12, [4, 10, 18, 20], 2⟩,
    .sector ⟨12, [10, 18, 20, 4], 1⟩,
    .sector ⟨12, [10, 18, 20, 4], 2⟩,
    .sector ⟨20, [12, 23, 17], 2⟩,
    .sector ⟨22, [14, 19, 21], 1⟩,
    .sector ⟨22, [14, 19, 21], 2⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 10 0x321021988296987676a582753275529375837531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25604 : FaceCase 12 Order12.bounds tab12 where
  index := 25604
  code := ⟨"12 bcd,adef,agh,ahieb,bdijf,bejg,cfjk,cld,dKe,eLgf,gLI,hJK",12,0xa10000840001500014001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a698d1848,0x6d60895de58,0x10ad9c65,0x22063,0x45273,0xfbd2275,0x2a483,0x4d693,0x324a3,0x4dab3,0xa5e4c4,0x9daad4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨8, [16, 18, 10, 2, 6], 2⟩,
    .fan ⟨6,16,8,2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨10,2,8,18⟩,
    .fan ⟨18,12,10,8⟩]
  tree := .box (.close 4 0x9064905450819041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25769 : FaceCase 12 Order12.bounds tab12 where
  index := 25769
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,beg,cfIk,cld,dGKj,eiKL,gIJl,hkJ",12,0x610002840010100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0xeb51845,0xdadde55,0x835699d9c68,0x44a064,0x8cd274,0x7de48532278,0x522c3,0x42ad3,0x4ab03,0x52713,0x5eb23,0x52d33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨10, [8, 12, 2], 1⟩,
    .sector ⟨16, [6, 13, 21, 18], 1⟩,
    .fan ⟨2,6,8,10⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 6 0x407676536043754175316480)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25770 : FaceCase 12 Order12.bounds tab12 where
  index := 25770
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,beg,cfIkl,cld,dGK,eKL,gIJl,gkJh",12,0x614002840000100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x835699d9c68,0x8956065,0x11a4d275,0x7de48532278,0x522c3,0x5a8c3,0x42ad3,0x56ed3,0x5eb23,0x52d33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨12, [10, 17, 20, 22, 4], 1⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 1 0x8540)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
