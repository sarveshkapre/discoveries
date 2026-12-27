"""Deliberately change the prediction at modulus 64 in each direction."""
import layers
orig=layers.terms
def rejected(n,add):
    extra=frozenset([(n,0,False)])
    layers.terms=lambda e: (orig(e)|extra if add else orig(e)-extra)
    try:
        layers.verify(6)
    except AssertionError as exc:
        assert exc.args[0][-1]==('unexpected hit' if add else 'missing hit')
        print('rejected',('adding' if add else 'deleting'),'x =',n,exc.args[0][-1])
    else:
        raise AssertionError('Incorrect language accepted.')
    finally:
        layers.terms=orig
rejected(138,False)
rejected(139,True)
